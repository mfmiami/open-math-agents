import DensityModuli
import SieveParity

/-!
# Density zero for possible odd exponents

Every divisor of a realized odd exponent is 1 modulo 6. Moduli made of
forbidden primes give coverings of arbitrarily small density.
-/

namespace OddExponentDensity
open Finset DensityModuli Filter Topology

def allowed (e : ℕ) : Bool :=
  e != 0 && e.primeFactorsList.all (fun p ↦ p%6==1)

theorem necessary {n a b e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : PrimeCoordinates.core n=2^a*5^b) (side : e=a ∨ e=b) (odd : Odd e) :
    allowed e=true := by
  have pos : e≠0 := by obtain ⟨k,hk⟩ := odd; omega
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq]
  exact ⟨pos,fun p hp ↦ SieveParity.odd_divisors h same side odd (Nat.dvd_of_mem_primeFactorsList hp)⟩

private theorem coprime {m e : ℕ} (clean : Clean m) (good : allowed e=true) : m.Coprime e := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at good
  by_contra bad
  obtain ⟨p,prime,pm,pe⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have r := good.2 p ((Nat.mem_primeFactorsList good.1).mpr ⟨prime,pe⟩)
  exact clean p prime pm (by omega)

private theorem clean_enlarge {m : ℕ} (h : Clean m) : Clean (enlarge m) := by
  intro p prime div
  rcases prime.dvd_mul.mp div with dm|dp
  · exact h p prime dm
  · obtain ⟨q,mem,pq⟩ := (prime.prime.dvd_finsetProd_iff _).mp dp
    obtain ⟨qp,r,_⟩ := (mem_filter.mp mem).2
    have eq := (Nat.prime_dvd_prime_iff_eq prime qp).mp pq
    omega

def modulus : ℕ → ℕ
  | 0 => 6
  | k+1 => enlarge (modulus k)

theorem modulus_data (k : ℕ) : 0 < modulus k ∧ 3∣modulus k ∧ Clean (modulus k) ∧
    3+(k:ℝ)/2 ≤ ratio (modulus k) := by
  induction k with
  | zero =>
    refine ⟨by decide,by decide,?_,?_⟩
    · intro p prime div
      change p∣6 at div
      have pc := prime.dvd_mul.mp (show p∣2*3 from div)
      rcases pc with d|d
      · rw [(Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d]; decide
      · rw [(Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp d]; decide
    · norm_num [modulus,ratio,show Nat.totient 6=2 by decide]
  | succ k ih =>
    obtain ⟨pos,three,clean,low⟩ := ih
    have pp : 0 < ∏ p∈fresh (modulus k),p := Finset.prod_pos (fun p hp ↦ (mem_filter.mp hp).2.1.pos)
    have grow := step pos three
    refine ⟨Nat.mul_pos pos pp,dvd_mul_of_dvd_left three _,clean_enlarge clean,?_⟩
    change _ ≤ ratio (enlarge (modulus k))
    push_cast
    linarith

/-- A partial final period costs at most one full block of candidates. -/
theorem block_bound (P : ℕ → Prop) [DecidablePred P] (m t : ℕ) (pos : 0 < m)
    (blocks : ∀ k, Nat.count P (k*m) ≤ k*t) (N : ℕ) :
    (Nat.count P N:ℝ) ≤ (t:ℝ)/m*N+t := by
  have a := Nat.count_monotone P (show N≤(N/m+1)*m by
    rw [Nat.succ_mul]; have := Nat.mod_lt N pos; have := Nat.div_add_mod N m; rw [Nat.mul_comm m] at this; omega)
  have b := a.trans (blocks _)
  calc
    _ ≤ (((N/m+1)*t:ℕ):ℝ) := by exact_mod_cast b
    _ ≤ ((N:ℝ)/m+1)*t := by
      push_cast
      gcongr
      exact Nat.cast_div_le
    _ = _ := by ring

theorem coprime_count (m k : ℕ) : Nat.count m.Coprime (k*m)=k*m.totient := by
  have one : Nat.count m.Coprime m=m.totient := by rw [Nat.count_eq_card_filter_range]; rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.count_add,ih,Nat.succ_mul]
    simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_mul_right_add_right] using congrArg (k*m.totient+·) one

def count (N : ℕ) := Nat.count (fun e ↦ allowed e=true) N

theorem zero_density : Tendsto (fun N : ℕ ↦ (count N:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  let m := modulus k
  obtain ⟨pos,_,clean,grow⟩ := modulus_data k
  change 0 < m at pos
  change Clean m at clean
  change 3+(k:ℝ)/2 ≤ (m:ℝ)/(m.totient:ℝ) at grow
  have tp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr pos
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have hk' := (div_lt_iff₀ he).mp hk
  have g := (le_div_iff₀ tp).mp grow
  have small : (m.totient:ℝ)/m < ε/2 := by
    apply (div_lt_iff₀ mp).mpr
    nlinarith [mul_lt_mul_of_pos_right hk' tp,mul_le_mul_of_nonneg_right g he.le,mul_pos he tp]
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(m.totient:ℝ)/ε)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with N nK npos
  have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0 < N)
  have hN : (2*(m.totient:ℝ))/ε < N := hK.trans_le (by exact_mod_cast nK)
  have rest := (div_lt_iff₀ he).mp hN
  have raw := block_bound (fun e ↦ allowed e=true) m m.totient pos (fun j ↦
    (Nat.count_mono_left (fun i _ hi ↦ coprime clean hi)).trans_eq (coprime_count m j)) N
  change (count N:ℝ) ≤ _ at raw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ np).mpr
  nlinarith only [mul_lt_mul_of_pos_right small np,raw,rest]

end OddExponentDensity
#print axioms OddExponentDensity.necessary
#print axioms OddExponentDensity.zero_density
