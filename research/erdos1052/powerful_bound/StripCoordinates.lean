import StripBalance
import GoogolClassification

/-! Translate the powerful-part decomposition into the exact residual balance. -/
namespace StripCoordinates
open Finset PrimeCoordinates StripBalance
open OMA.R_Erdos1052_erdos_1052_R1

private theorem primes {n p : ℕ} (hp : p∈simple n) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors (simple_sub n hp)

private theorem away_core {n p : ℕ} (hp : p∈simple n) : ¬p∣core n := by
  intro dv
  have mem := Nat.mem_primeFactors.mpr ⟨primes hp,dv,ppart_ne_zero (repeated_sub n)⟩
  have fact := primeFactors_ppart (repeated_sub n)
  change (core n).primeFactors=repeated n at fact
  exact (mem_sdiff.mp hp).2 (fact ▸ mem)

private theorem balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    sigma (core n)*shifts (simple n)=2*core n*base (simple n) := by
  have eq := (split_sigma n).trans (prod_eq_two_mul h)
  calc _ = 2*n := by unfold shifts; linear_combination eq
       _ = 2*core n*base (simple n) := by
         conv_lhs => rw [←split_base h.2.ne']
         unfold base; ring

private theorem sigma_pos {a b : ℕ} (ap : 0<a) (bp : 0<b) :
    sigma (2^a*5^b)=(1+2^a)*(1+5^b) := by
  have five : Nat.Prime 5 := by decide
  rw [sigma,Nat.primeFactors_mul (by positivity) (by positivity),Nat.primeFactors_prime_pow ap.ne' Nat.prime_two,
    Nat.primeFactors_prime_pow bp.ne' five]
  rw [show ({2}:Finset ℕ)∪{5}={2,5} by decide,Finset.prod_insert (by decide : 2∉({5}:Finset ℕ)),Finset.prod_singleton]
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,five.factorization_pow]
  simp

theorem positive {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (ap : 0<a) (bp : 0<b) : State b (1+2^a) (2*2^a) 1 (simple n) := by
  refine ⟨fun _ hp ↦ primes hp,?_,fun _ hp ↦ (primes hp).not_dvd_one,?_⟩
  · intro p hp d
    rcases (primes hp).dvd_mul.mp (show p∣2*5 from d) with two|five
    · exact away_core hp (same ▸ dvd_mul_of_dvd_left (two.trans (dvd_pow_self _ ap.ne')) _)
    · exact away_core hp (same ▸ dvd_mul_of_dvd_right (five.trans (dvd_pow_self _ bp.ne')) _)
  · have eq := balance h
    rw [same,sigma_pos ap bp] at eq
    linear_combination eq

theorem zero {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=5^b) (bp : 0<b) :
    (∃ S, State b 1 2 1 S) ∨ (∃ S, State b 3 4 1 S) := by
  have five : Nat.Prime 5 := by decide
  have sg : sigma (5^b)=1+5^b := by
    rw [sigma,Nat.primeFactors_prime_pow bp.ne' five,Finset.prod_singleton,five.factorization_pow]
    simp
  have eq := balance h
  rw [same,sg] at eq
  have free {p : ℕ} (mem : p∈simple n) (ne : p≠2) : ¬p∣10 := by
    intro d
    rcases (primes mem).dvd_mul.mp (show p∣2*5 from d) with two|dv
    · exact ne ((Nat.prime_dvd_prime_iff_eq (primes mem) Nat.prime_two).mp two)
    · exact away_core mem (same ▸ dv.trans (dvd_pow_self _ bp.ne'))
  by_cases hit : 2∈simple n
  · right
    refine ⟨(simple n).erase 2,fun _ hp ↦ primes (mem_of_mem_erase hp),
      fun _ hp ↦ free (mem_of_mem_erase hp) (mem_erase.mp hp).1,
      fun _ hp ↦ (primes (mem_of_mem_erase hp)).not_dvd_one,?_⟩
    rw [shifts,base,←Finset.mul_prod_erase (simple n) (fun p : ℕ ↦ p+1) hit,
      ←Finset.mul_prod_erase (simple n) (fun p : ℕ ↦ p) hit] at eq
    unfold shifts base
    linear_combination eq
  · left
    exact ⟨simple n,fun _ hp ↦ primes hp,fun _ hp ↦ free hp (fun e ↦ hit (e ▸ hp)),
      fun _ hp ↦ (primes hp).not_dvd_one,by simpa using eq⟩

end StripCoordinates
#print axioms StripCoordinates.positive
#print axioms StripCoordinates.zero
