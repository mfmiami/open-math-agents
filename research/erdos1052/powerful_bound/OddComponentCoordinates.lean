import PrimePowerBalance
import GoogolClassification

/-! The coordinate balance for an arbitrary odd repeated prime. -/
namespace OddComponentCoordinates
open Finset PrimeCoordinates PrimePowerBalance
open OMA.R_Erdos1052_erdos_1052_R1

theorem core_exponent {n p : ℕ} : (core n).factorization p≠1 := by
  have fact := factorization_ppart (repeated_sub n) p
  change (core n).factorization p=_ at fact
  rw [fact]
  split_ifs with hp
  · exact (mem_filter.mp hp).2
  · decide

theorem coordinates {r a b : ℕ} (pr : r.Prime) (odd : r≠2) :
    (2^a*r^b).factorization 2=a ∧ (2^a*r^b).factorization r=b := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ pr.ne_zero),
    Nat.prime_two.factorization_pow,pr.factorization_pow]
  simp [odd,Ne.symm odd]

theorem positive {n r a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*r^b)
    (pr : r.Prime) (odd : r≠2) (ap : 0 < a) (bp : 0 < b) :
    State r b (1+2^a) (2*2^a) 1 (simple n) := by
  have ps {p : ℕ} (hp : p∈simple n) := Nat.prime_of_mem_primeFactors (simple_sub n hp)
  have free {p : ℕ} (hp : p∈simple n) : ¬p∣core n := by
    intro dv
    have mem := Nat.mem_primeFactors.mpr ⟨ps hp,dv,ppart_ne_zero (repeated_sub n)⟩
    have fact := primeFactors_ppart (repeated_sub n)
    change (core n).primeFactors=repeated n at fact
    exact (mem_sdiff.mp hp).2 (fact ▸ mem)
  have sg : sigma (2^a*r^b)=(1+2^a)*(1+r^b) := by
    obtain ⟨one,two⟩ := coordinates (a:=a) (b:=b) pr odd
    rw [sigma,Nat.primeFactors_mul (by positivity) (pow_ne_zero _ pr.ne_zero),
      Nat.primeFactors_prime_pow ap.ne' Nat.prime_two,Nat.primeFactors_prime_pow bp.ne' pr]
    rw [singleton_union,Finset.prod_insert (by simpa using Ne.symm odd : 2∉({r}:Finset ℕ)),Finset.prod_singleton,one,two]
  refine ⟨fun _ hp ↦ ps hp,?_,fun _ hp ↦ (ps hp).not_dvd_one,pr.odd_of_ne_two odd,?_⟩
  · intro p hp d
    rcases (ps hp).dvd_mul.mp d with two|other
    · exact free hp (same ▸ dvd_mul_of_dvd_left (two.trans (dvd_pow_self _ ap.ne')) _)
    · exact free hp (same ▸ dvd_mul_of_dvd_right (other.trans (dvd_pow_self _ bp.ne')) _)
  · have eq := (split_sigma n).trans (prod_eq_two_mul h)
    have rhs : 2*n=(2*2^a)*r^b*base (simple n) := by
      calc 2*n = 2*((∏ p∈simple n,p)*core n) := congrArg (2*·) (split_base h.2.ne').symm
           _ = _ := by rw [same]; unfold base; ring
    rw [same,sg,rhs] at eq
    unfold shifts
    linear_combination eq

/-- At most one repeated odd prime supplies the requested representation of the powerful part. -/
theorem represent {n K : ℕ} (cap : n.factorization 2≤K) (few : ((repeated n).erase 2).card≤1) :
    ∃ a≤K, ∃ r : ℕ, r.Prime ∧ r≠2 ∧ ∃ b : ℕ, core n=2^a*r^b := by
  let T := (repeated n).erase 2
  let a := if 2∈repeated n then n.factorization 2 else 0
  have ac : a≤K := by dsimp [a]; split_ifs <;> omega
  have prodEq : core n=2^a*∏ p∈T,p^n.factorization p := by
    by_cases mem : 2∈repeated n
    · exact (Finset.mul_prod_erase (repeated n) (fun p : ℕ ↦ p^n.factorization p) mem).symm.trans
        (by simp only [a,if_pos mem,T])
    · simp [core,T,a,mem]
  by_cases empty : T=∅
  · exact ⟨a,ac,3,by decide,by decide,0,by simpa [empty] using prodEq⟩
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  change T.card≤1 at few
  obtain ⟨r,eq⟩ := Finset.card_eq_one.mp (by omega : T.card=1)
  have hit : r∈T := eq ▸ mem_singleton_self _
  have mem := mem_erase.mp hit
  exact ⟨a,ac,r,Nat.prime_of_mem_primeFactors (repeated_sub n mem.2),mem.1,n.factorization r,by simpa [eq] using prodEq⟩

end OddComponentCoordinates
#print axioms OddComponentCoordinates.positive
#print axioms OddComponentCoordinates.represent
