import OcticSieveModuli
import SplitBinaryExponent
import UniformExponentWindows

/-! Upper Banach density zero for the surviving binary exponents congruent to two modulo four. -/
namespace ThinBinaryWindows
open Finset Filter Topology PrimeCoordinates OcticSieveModuli

def eligible (a : ℕ) := a%4=2 ∧ ∀ p∈a.primeFactors, p=5 ∨ ¬Bad p
instance (a : ℕ) : Decidable (eligible a) := by unfold eligible; infer_instance

theorem necessary {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (layer : a%4=2) : eligible a := by
  refine ⟨layer,?_⟩
  intro p mem
  by_cases five : p=5
  · exact Or.inl five
  right
  intro bad
  obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp mem
  have fac : a=2*(a/2) := by omega
  have half : p∣a/2 := (pr.dvd_mul.mp (fac ▸ div : p∣2*(a/2))).resolve_left
    (fun dvd ↦ by obtain rfl := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dvd; exact (by decide : ¬Bad 2) bad)
  have mod := SplitBinaryExponent.divisor_condition h same layer half
    (fun dvd ↦ five ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dvd).symm)
  rcases bad with l|r <;> omega

theorem coprime {a w : ℕ} (ok : eligible a) (pure : Pure w) : w.Coprime a := by
  by_contra bad
  obtain ⟨p,pr,pw,pa⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨neg,five⟩ := pure p pr pw
  have layer := ok.1
  exact ((ok.2 p (Nat.mem_primeFactors.mpr ⟨pr,pa,by omega⟩)).resolve_left five) neg

def count (S N : ℕ) := Nat.count (fun i ↦ eligible (S+i)) N

theorem uniform {ε : ℝ} (ep : 0<ε) : ∀ᶠ N in atTop, ∀ S, (count S N:ℝ)/N < ε := by
  let δ := min (ε/2) (1/2)
  have dp : 0<δ := lt_min (by linarith) (by norm_num)
  have ds : δ<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨w,wp,pure,small⟩ := OcticSieveModuli.small dp ds
  have frac := small.trans_le (min_le_left _ _)
  have van := tendsto_const_div_atTop_nhds_zero_nat (2*(w.totient:ℝ))
  filter_upwards [van.eventually_lt_const (by linarith : 0<ε/2),eventually_ge_atTop 1] with N tail np S
  have raw := UniformExponentWindows.interval_proportion w.Coprime w w.totient (by omega)
    (OddExponentDensity.coprime_count w) S N np
  have sub : count S N ≤ Nat.count (fun i ↦ w.Coprime (S+i)) N :=
    Nat.count_mono_left (fun _ _ hi ↦ coprime hi pure)
  have le := div_le_div_of_nonneg_right (show (count S N:ℝ)≤(Nat.count (fun i ↦ w.Coprime (S+i)) N:ℝ) by exact_mod_cast sub) (Nat.cast_nonneg (α:=ℝ) N)
  change 2*(w.totient:ℝ)/N < ε/2 at tail
  linarith
end ThinBinaryWindows
#print axioms ThinBinaryWindows.necessary
#print axioms ThinBinaryWindows.uniform
