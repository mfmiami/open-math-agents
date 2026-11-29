import ExponentWitnesses

/-!
# A size bound from prime divisors of an odd exponent

Each distinct prime d that is 5 modulo 6 requires a different squared
prime in the powerful part. The witness is at least 2d+1, except when
d divides z+1, in which case it can equal d itself.
-/

namespace ExponentWitnesses
open Finset PrimeCoordinates PrimeQuotients

def lower (z d : ℕ) := if d∣1+z then d else 2*d+1
def witnessPart (n z : ℕ) := ∏ r∈witnesses n z,r^n.factorization r

theorem part_dvd_core (n z : ℕ) : witnessPart n z∣core n := by
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨pf,_,_,ev⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨pf,by obtain ⟨k,hk⟩ := ev; omega⟩

theorem product_bound {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (zm : z%3=2) (zo : Odd (n.factorization z)) :
    (∏ d∈badDivisors (n.factorization z), (lower z d)^2) ≤ witnessPart n z := by
  classical
  let D := badDivisors (n.factorization z)
  have all (d : D) := forced h no9 zm zo d.property
  choose f mem idx qr sq loc using all
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [←idx a,←idx b,eq]
  have fmin (d : D) : lower z d ≤ f d := by
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem d)).1
    have gt := pp.one_lt
    rcases loc d with ⟨eq,div⟩|div
    · simp [lower,div,eq]
    · have b := Nat.le_of_dvd (by omega : 0 < f d-1) div
      unfold lower
      split <;> omega
  calc
    _ = ∏ d∈D.attach,(lower z d.val)^2 := (prod_attach D (fun d ↦ (lower z d)^2)).symm
    _ ≤ ∏ d∈D.attach,(f d)^n.factorization (f d) := by
      apply Finset.prod_le_prod'
      intro d _
      have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem d)).1
      have high := (pp.pow_dvd_iff_le_factorization h.2.ne').mp (sq d)
      exact (Nat.pow_le_pow_left (fmin d) 2).trans
        (Nat.pow_le_pow_right pp.pos high)
    _ = ∏ r∈D.attach.image f,r^n.factorization r := (Finset.prod_image (s:=D.attach) (f:=fun r : ℕ ↦ r^n.factorization r) inj.injOn).symm
    _ ≤ witnessPart n z := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro r hr
        obtain ⟨d,_,rfl⟩ := mem_image.mp hr
        exact mem d
      · intro r hr _
        exact Nat.succ_le_of_lt (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos _)

theorem binary_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (odd : Odd (n.factorization 2)) :
    (∏ d∈badDivisors (n.factorization 2), (2*d+1)^2) ≤ witnessPart n 2 := by
  refine LE.le.trans ?_ (product_bound h no9 (z:=2) (by decide) odd)
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro d hd
  have dm := (mem_filter.mp hd).2
  have no : ¬d∣1+2 := by
    intro dvd
    have small := Nat.le_of_dvd (by decide : 0 < 1+2) dvd
    omega
  simp [lower,no]

/-- An odd binary exponent divisible by 55 forces both 11² and 683². -/
theorem binary_fifty_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (odd : Odd (n.factorization 2)) (div : 55∣n.factorization 2) : (11*683)^2∣n := by
  have nz : n.factorization 2≠0 := by obtain ⟨k,hk⟩ := odd; omega
  have force (d p : ℕ) (dp : Nat.Prime d) (dm : d%6=5) (dd : d∣55)
      (pp : Nat.Prime p) (eq : quotient 2 d=p) : p^2∣n := by
    have mem : d∈badDivisors (n.factorization 2) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨dp,dd.trans div,nz⟩,dm⟩
    obtain ⟨r,hr,_,rq,sq,_⟩ := forced h no9 (z:=2) (by decide) odd mem
    have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
    exact (Nat.prime_dvd_prime_iff_eq rp pp).mp (eq ▸ rq) ▸ sq
  rw [mul_pow]
  exact (by decide : Nat.Coprime (11^2) (683^2)).mul_dvd_of_dvd_of_dvd
    (force 5 11 (by decide) (by decide) (by decide) (by decide) (by decide))
    (force 11 683 (by decide) (by decide) (by decide) (by norm_num1) (by decide +kernel))

end ExponentWitnesses
#print axioms ExponentWitnesses.product_bound
#print axioms ExponentWitnesses.binary_bound
#print axioms ExponentWitnesses.binary_fifty_five
