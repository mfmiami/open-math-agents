import ExponentWitnesses
import ForbiddenPrimeModuli
import OddExponentDensity

/-!
# Density zero under a bound on the number of repeated prime witnesses

For every fixed J, positive integers with at most J distinct prime divisors
that are 5 modulo 6 have density zero. Consequently so do the odd
exponents carried by any prime 2 modulo 3 in the unitary perfect numbers
with 9 ∤ n and at most J available witnesses. The primes may vary with n.
-/

namespace BoundedWitnessDensity
open Finset Filter Topology ExponentWitnesses ForbiddenPrimeModuli

def few (J e : ℕ) : Prop := e≠0 ∧ (badDivisors e).card≤J
instance (J e : ℕ) : Decidable (few J e) := by unfold few; infer_instance

def count (J N : ℕ) := Nat.count (few J) N

private theorem uncovered {J e : ℕ} (he : few J e) (T : Finset ℕ) (size : T.card=J+1)
    (pure : ∀ m∈T,Pure m) (disj : ∀ m∈T,∀ j∈T,m≠j → m.Coprime j) :
    ∃ m∈T,m.Coprime e := by
  by_contra! none
  let f (m : ℕ) := (m.gcd e).minFac
  have info (m : ℕ) (hm : m∈T) : Nat.Prime (f m) ∧ f m∣m ∧ f m∣e := by
    have neq : m.gcd e≠1 := none m hm
    exact ⟨Nat.minFac_prime neq,(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
  have le : T.card≤(badDivisors e).card := by
    apply Finset.card_le_card_of_injOn f
    · intro m hm
      obtain ⟨prime,md,ed⟩ := info m hm
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,ed,he.1⟩,pure m hm _ prime md⟩
    · intro m hm j hj same
      by_contra diff
      obtain ⟨prime,md,_⟩ := info m hm
      have jd := (info j hj).2.1
      rw [←same] at jd
      exact prime.not_dvd_one ((disj m hm j hj diff).gcd_eq_one ▸ Nat.dvd_gcd md jd)
  have bound := he.2
  omega

private theorem window_bound {J N : ℕ} (T : Finset ℕ) (size : T.card=J+1)
    (good : ∀ m∈T, 1 < m ∧ Pure m) (disj : ∀ m∈T,∀ j∈T,m≠j → m.Coprime j) :
    (count J N:ℝ) ≤ (∑ m∈T, (m.totient:ℝ)/m)*N+∑ m∈T,(m.totient:ℝ) := by
  let windows (m : ℕ) := (range N).filter m.Coprime
  have sub : (range N).filter (few J) ⊆ T.biUnion windows := by
    intro e hm
    obtain ⟨rng,h⟩ := mem_filter.mp hm
    obtain ⟨m,mem,cop⟩ := uncovered h T size (fun x hx ↦ (good x hx).2) disj
    exact mem_biUnion.mpr ⟨m,mem,mem_filter.mpr ⟨rng,cop⟩⟩
  have a : count J N ≤ ∑ m∈T,(windows m).card := by
    rw [count,Nat.count_eq_card_filter_range]
    exact (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ((∑ m∈T,(windows m).card:ℕ):ℝ) := by exact_mod_cast a
    _ = ∑ m∈T,((windows m).card:ℝ) := by simp
    _ ≤ ∑ m∈T,((m.totient:ℝ)/m*N+m.totient) := by
      apply sum_le_sum
      intro m hm
      have pos : 0 < m := lt_trans Nat.zero_lt_one (good m hm).1
      have block := OddExponentDensity.block_bound m.Coprime m m.totient pos
        (fun k ↦ (OddExponentDensity.coprime_count m k).le) N
      simpa only [Nat.count_eq_card_filter_range,windows] using block
    _ = _ := by rw [sum_add_distrib,sum_mul]

theorem zero_density (J : ℕ) : Tendsto (fun N : ℕ ↦ (count J N:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := J+1
  have kp : (0:ℝ) < k := by exact_mod_cast Nat.succ_pos J
  let δ := min (ε/(2*k:ℝ)) (1/2)
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  have ds : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨T,size,good,disj⟩ := pack k dp ds
  have sd : (∑ m∈T,(m.totient:ℝ)/m) ≤ ε/2 := by
    have le := Finset.sum_le_sum (s:=T) (fun m hm ↦ (good m hm).2.2.le)
    have kk : (k:ℝ)*δ ≤ ε/2 := by
      have temp := (le_div_iff₀ (show 0 < 2*(k:ℝ) by positivity)).mp
        (min_le_left (ε/(2*k:ℝ)) (1/2) : δ≤ε/(2*k:ℝ))
      nlinarith
    simpa [size,nsmul_eq_mul] using le.trans (by simpa [size,nsmul_eq_mul] using kk : (∑ _m∈T,δ)≤ε/2)
  let B := ∑ m∈T,(m.totient:ℝ)
  obtain ⟨K,hK⟩ := exists_nat_gt (2*B/ε)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with N nK npos
  have np : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have rest := (div_lt_iff₀ he).mp (hK.trans_le (show (K:ℝ)≤N by exact_mod_cast nK))
  have raw := window_bound (N:=N) T size (fun m hm ↦ ⟨(good m hm).1,(good m hm).2.1⟩) disj
  change _ ≤ _ + B at raw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ np).mpr
  nlinarith only [mul_le_mul_of_nonneg_right sd np.le,raw,rest]

noncomputable def realized (J N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun e ↦ Odd e ∧ ∃ n z, Erdos1052.IsUnitaryPerfect n ∧ ¬9∣n ∧
    z%3=2 ∧ n.factorization z=e ∧ (witnesses n z).card≤J)

theorem exponent_density_zero (J : ℕ) :
    Tendsto (fun N : ℕ ↦ ((realized J N).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  apply squeeze_zero (fun _ ↦ by positivity) _ (zero_density J)
  intro N
  have sub : realized J N ⊆ (range N).filter (few J) := by
    intro e mem
    obtain ⟨rng,odd,n,z,h,no9,zm,rfl,budget⟩ := mem_filter.mp mem
    have ne : n.factorization z≠0 := by obtain ⟨k,hk⟩ := odd; omega
    exact mem_filter.mpr ⟨rng,ne,(distinct_count h no9 zm odd).trans budget⟩
  have le := card_le_card sub
  have bound : (realized J N).card ≤ count J N := by
    rw [count,Nat.count_eq_card_filter_range]; exact le
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end BoundedWitnessDensity
#print axioms BoundedWitnessDensity.zero_density
#print axioms BoundedWitnessDensity.exponent_density_zero
