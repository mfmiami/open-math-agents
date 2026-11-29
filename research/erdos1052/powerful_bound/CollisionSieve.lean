import CoreCongruences

/-!
# Collisions in the simple prime factors

Suppose the powerful part of n is supported on 2 and 5. Any other prime
forced by a unitary divisor-sum factor must occur exactly once. A second
demand for that prime rules out the proposed powerful part. A certificate
is a list of primes, with all arithmetic checked by the Lean kernel.
-/

namespace CollisionSieve
open Finset PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

/-- A repeated demand for a prime already removed closes the certificate. -/
def collision : List ℕ → ℕ → ℕ → Bool
  | [],_,_ => false
  | p::ps,u,used => CoreRows.checkPrime p && decide (¬p∣10 ∧ p∣u) &&
    (decide (p∣used) || collision ps ((u/p)*(1+p)) (used*p))

private theorem replay_sound (ps : List ℕ) {u v used : ℕ} {S : Finset ℕ}
    (primes : ∀ q∈S, Nat.Prime q) (fresh : ∀ q∈S, ¬q∣used)
    (away : ∀ q, Nat.Prime q → ¬q∣10 → ¬q∣v)
    (bal : u*(∏ q∈S,(1+q)) ∣ v*∏ q∈S,q)
    (checked : collision ps u used=true) : False := by
  induction ps generalizing S u used with
  | nil => simp [collision] at checked
  | cons p ps ih =>
    simp only [collision,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨prime,hout,pu⟩,close⟩ := checked
    have pp := CoreRows.checkPrime_sound prime
    have pd := (dvd_mul_of_dvd_left pu _).trans bal
    have prod := (pp.dvd_mul.mp pd).resolve_left (away p pp hout)
    obtain ⟨q,hq,div⟩ := (pp.prime.dvd_finsetProd_iff _).mp prod
    have mem : p∈S := (Nat.prime_dvd_prime_iff_eq pp (primes q hq)).mp div ▸ hq
    have next := close.resolve_left (fresh p mem)
    apply ih (S:=S.erase p) (fun q h ↦ primes q (Finset.mem_of_mem_erase h)) _ _ next
    · intro q hq d
      obtain ⟨ne,memq⟩ := Finset.mem_erase.mp hq
      have divp := ((primes q memq).dvd_mul.mp d).resolve_left (fresh q memq)
      exact ne ((Nat.prime_dvd_prime_iff_eq (primes q memq) pp).mp divp)
    · have before := bal
      rw [← Finset.mul_prod_erase S (fun q : ℕ ↦ 1+q) mem,
        ← Finset.mul_prod_erase S (fun q : ℕ ↦ q) mem] at before
      apply Nat.dvd_of_mul_dvd_mul_left pp.pos
      convert before using 1
      · calc
          _ = ((u/p)*p)*((1+p)*(∏ q∈S.erase p,(1+q))) := by ring
          _ = _ := by rw [Nat.div_mul_cancel pu]
      · ring

/-- Every certificate against a divisor of σ*(A) excludes the whole core A. -/
theorem excludes {n a b u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (div : u∣sigma (core n))
    (ps : List ℕ) (ok : collision ps u 1=true) : False := by
  have identity : sigma (core n)*(∏ p∈simple n,(1+p)) = (2*core n)*∏ p∈simple n,p := calc
    _ = sigma n := by simpa only [Nat.add_comm 1,mul_comm (sigma (core n))] using split_sigma n
    _ = 2*n := prod_eq_two_mul h
    _ = _ := by rw [Nat.mul_assoc,Nat.mul_comm (core n),split_base h.2.ne']
  apply replay_sound ps (S:=simple n) (v:=2*core n) (fun p hp ↦ Nat.prime_of_mem_primeFactors (simple_sub n hp))
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors (simple_sub n hp)).not_dvd_one) _ _ ok
  · intro q prime out d
    rw [same] at d
    rcases prime.dvd_mul.mp d with t|t
    · exact out (t.trans (by decide : 2∣10))
    rcases prime.dvd_mul.mp t with t|t
    · exact out ((prime.dvd_of_dvd_pow t).trans (by decide : 2∣10))
    · exact out ((prime.dvd_of_dvd_pow t).trans (by decide : 5∣10))
  · rw [←identity]; exact Nat.mul_dvd_mul_right div _

theorem base_shift {n a b z : ℕ} (same : core n=2^a*5^b) (side : z=2 ∨ z=5)
    (pos : 0<(if z=2 then a else b)) :
    1+z^(if z=2 then a else b)∣sigma (core n) := by
  rw [same]
  have term (r e : ℕ) (eq : (2^a*5^b).factorization r=e) (ep : 0<e) :
      1+r^e∣sigma (2^a*5^b) := by
    have present : r∈(2^a*5^b).primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,eq]; omega
    rw [←eq]; exact Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^(2^a*5^b).factorization p) present
  rcases side with rfl|rfl
  · change 0<a at pos
    apply term 2 a _ pos
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
        Nat.prime_two.factorization_pow,(by decide : Nat.Prime 5).factorization_pow]; simp
  · change 0<b at pos
    apply term 5 b _ pos
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
        Nat.prime_two.factorization_pow,(by decide : Nat.Prime 5).factorization_pow]; simp

theorem exclude_odd_multiple {n a b z d t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : z=2 ∨ z=5) (pos : 0<d)
    (factor : (if z=2 then a else b)=d*(2*t+1))
    (ps : List ℕ) (ok : collision ps (1+z^d) 1=true) : False := by
  have positive : 0<(if z=2 then a else b) := factor ▸ Nat.mul_pos pos (by omega)
  have shift := base_shift same side positive
  rw [factor,pow_mul] at shift
  have odd : Odd (2*t+1) := ⟨t,rfl⟩
  have div := odd.nat_add_dvd_pow_add_pow (z^d) 1
  rw [one_pow,Nat.add_comm (z^d) 1,Nat.add_comm ((z^d)^(2*t+1)) 1] at div
  exact excludes h same (div.trans shift) ps ok

end CollisionSieve
#print axioms CollisionSieve.excludes
#print axioms CollisionSieve.exclude_odd_multiple

#print axioms CollisionSieve.base_shift
