import PrimeQuotients
import PeelingTheory

/-!
# Distinct repeated prime witnesses for divisors of an exponent

Suppose 9 does not divide a unitary perfect number. A prime that is 2
modulo 3 and occurs to an odd exponent already uses the available factor
of 3 in the unitary divisor sum. Every prime divisor d of that exponent
that is 5 modulo 6 forces its own different prime of positive even exponent.
-/

namespace ExponentWitnesses
open Finset PrimeCoordinates PrimeQuotients
open OMA.R_Erdos1052_erdos_1052_R1

def badDivisors (e : ℕ) := e.primeFactors.filter (fun d ↦ d%6=5)
def witnesses (n z : ℕ) := n.primeFactors.filter (fun r ↦
  r≠z ∧ r%6=5 ∧ Even (n.factorization r))

private theorem three_shift {z e : ℕ} (zm : z%3=2) (odd : Odd e) : 3∣1+z^e := by
  have div := odd.nat_add_dvd_pow_add_pow z 1
  rw [one_pow,Nat.add_comm z 1,Nat.add_comm (z^e) 1] at div
  exact dvd_trans (by omega : 3∣1+z) div

private theorem positive_exponent {n z : ℕ} (odd : Odd (n.factorization z)) : z∈n.primeFactors := by
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  obtain ⟨k,hk⟩ := odd; omega

theorem unique_odd_source {n z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (zm : z%3=2) (rm : r%3=2) (zo : Odd (n.factorization z)) (ro : Odd (n.factorization r)) :
    r=z := by
  by_contra diff
  have sz := positive_exponent zo
  have sr := positive_exponent ro
  have inside : r∈n.primeFactors.erase z := mem_erase.mpr ⟨diff,sr⟩
  have bal := prod_eq_two_mul h
  rw [←Finset.mul_prod_erase n.primeFactors (fun p : ℕ ↦ 1+p^n.factorization p) sz] at bal
  have two := Nat.mul_dvd_mul (three_shift zm zo) ((three_shift rm ro).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^n.factorization p) inside))
  exact no9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left (bal ▸ two))

/-- The indexed prime is present without an assumption on the power of 3 dividing n. -/
theorem candidate {n z d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (zm : z%3=2) (zo : Odd (n.factorization z)) (hd : d∈badDivisors (n.factorization z)) :
    ∃ r∈n.primeFactors, r≠z ∧ r%6=5 ∧ index z r=d ∧ r∣quotient z d ∧
      ((r=d ∧ d∣1+z) ∨ 2*d∣r-1) := by
  obtain ⟨pf,res⟩ := mem_filter.mp hd
  obtain ⟨dp,de,_⟩ := Nat.mem_primeFactors.mp pf
  obtain ⟨k,dk⟩ := de
  have odd := Nat.odd_mul.mp (dk ▸ zo)
  obtain ⟨r,rp,rm,nr,qr,idx,location⟩ := witness zm dp (by omega) odd.1
  have qd : r∣1+z^d := qr.trans ((equation (z:=z) odd.1) ▸ dvd_mul_right _ _)
  have diff : r≠z := by
    intro heq
    subst r
    have pw : z∣z^d := dvd_pow_self _ dp.ne_zero
    have un : z∣1 := (Nat.dvd_add_iff_left pw).mpr qd
    exact rp.not_dvd_one un
  have part := odd.2.nat_add_dvd_pow_add_pow (z^d) 1
  rw [one_pow,Nat.add_comm (z^d) 1,Nat.add_comm ((z^d)^k) 1,←pow_mul,←dk] at part
  have all := (qd.trans part).trans (Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^n.factorization p)
    (positive_exponent zo))
  rw [prod_eq_two_mul h] at all
  have div := (rp.dvd_mul.mp all).resolve_left (fun dt ↦ nr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dt))
  have ro := Nat.odd_iff.mp (rp.odd_of_ne_two nr)
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,div,h.2.ne'⟩,diff,by omega,idx,qr,location⟩

theorem forced {n z d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (zm : z%3=2) (zo : Odd (n.factorization z)) (hd : d∈badDivisors (n.factorization z)) :
    ∃ r∈witnesses n z, index z r=d ∧ r∣quotient z d ∧ r^2∣n ∧ ((r=d ∧ d∣1+z) ∨ 2*d∣r-1) := by
  obtain ⟨r,mem,diff,res,idx,qr,location⟩ := candidate h zm zo hd
  obtain ⟨rp,div,_⟩ := Nat.mem_primeFactors.mp mem
  have even : Even (n.factorization r) := by
    rcases Nat.even_or_odd (n.factorization r) with ev|od
    · exact ev
    · exact (diff (unique_odd_source h no9 zm (by omega) zo od)).elim
  have pos := rp.factorization_pos_of_dvd h.2.ne' div
  have high : 2≤n.factorization r := by obtain ⟨k,hk⟩ := even; omega
  exact ⟨r,mem_filter.mpr ⟨mem,diff,res,even⟩,idx,qr,(rp.pow_dvd_iff_le_factorization h.2.ne').mpr high,location⟩

theorem distinct_count {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (no9 : ¬9∣n)
    (zm : z%3=2) (zo : Odd (n.factorization z)) :
    (badDivisors (n.factorization z)).card ≤ (witnesses n z).card := by
  classical
  have sub : badDivisors (n.factorization z) ⊆ (witnesses n z).image (index z) := by
    intro d hd
    obtain ⟨r,hr,idx,_,_⟩ := forced h no9 zm zo hd
    exact mem_image.mpr ⟨r,hr,idx⟩
  exact (card_le_card sub).trans card_image_le

end ExponentWitnesses
#print axioms ExponentWitnesses.forced
#print axioms ExponentWitnesses.distinct_count

#print axioms ExponentWitnesses.candidate
