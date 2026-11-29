import CoreCongruences
import Mathlib.NumberTheory.Multiplicity

/-! Odd prime powers forced by the binary exponent of a unitary perfect number. -/
namespace ForcedOddPowers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1

private theorem odd_pos {t : ℕ} (h : Odd t) : 0 < t := by obtain ⟨u,rfl⟩ := h; omega

private theorem shift_odd {d : ℕ} (hd : 0 < d) : Odd (2^d+1) :=
  (even_two.pow_of_ne_zero hd.ne').add_one

private theorem odd_factor {p d : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (div : p ∣ 2^d+1) : p≠2 := by
  rintro rfl
  exact (shift_odd hd).not_two_dvd_nat div

private theorem lift {p d j : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (div : p∣2^d+1) (oj : Odd j) :
    emultiplicity p (2^(d*j)+1) = emultiplicity p (2^d+1) + emultiplicity p j := by
  have odd := hp.odd_of_ne_two (odd_factor hp hd div)
  have away : ¬p∣2^d := by
    intro yes
    have one := Nat.dvd_sub div yes
    exact hp.not_dvd_one (by simpa using one)
  simpa only [pow_mul,one_pow] using Nat.emultiplicity_pow_add_pow hp odd div away oj

private theorem persists {d j : ℕ} (oj : Odd j) : 2^d+1 ∣ 2^(d*j)+1 := by
  simpa only [one_pow,pow_mul] using oj.nat_add_dvd_pow_add_pow (2^d) 1

/-- At an odd prime multiplier larger than the old shift, some new prime divides the new shift. -/
private theorem new_prime {d : ℕ} (hd : 0 < d) :
    ∃ j p : ℕ, Odd j ∧ Nat.Prime p ∧ p∣2^(d*j)+1 ∧ ¬p∣2^d+1 := by
  obtain ⟨j,large,pj⟩ := Nat.exists_infinite_primes (2^d+2)
  have base : 1 < 2^d := one_lt_pow' (by decide) hd.ne'
  have oj := pj.odd_of_ne_two (by omega)
  have larger : 2^d+1 < 2^(d*j)+1 := by
    apply Nat.add_lt_add_right
    apply Nat.pow_lt_pow_right (by decide)
    simpa using (Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hd)
  by_contra! none
  have reverse : 2^(d*j)+1 ∣ 2^d+1 := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
    intro p
    by_cases h : p∈(2^(d*j)+1).primeFactors
    · obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp h
      have old := none j p oj prime div
      have lt : p < j := (Nat.le_of_dvd (by positivity) old).trans_lt (by omega)
      have away : ¬p∣j := fun hit ↦ (ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq prime pj).mp hit)
      have eq := lift prime hd old oj
      rw [emultiplicity_eq_zero.mpr away,add_zero] at eq
      apply (prime.pow_dvd_iff_le_factorization (by positivity)).mp
      apply pow_dvd_iff_le_emultiplicity.mpr
      rw [←eq]
      apply pow_dvd_iff_le_emultiplicity.mp
      exact (prime.pow_dvd_iff_le_factorization (by positivity)).mpr le_rfl
    · have z : (2^(d*j)+1).factorization p=0 := by
        rw [←Nat.support_factorization,Finsupp.mem_support_iff] at h
        simpa using h
      rw [z]; exact Nat.zero_le _
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by positivity) reverse)) larger

private theorem many {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∃ t : ℕ, Odd t ∧ ∃ S : Finset ℕ, S.card=k ∧ ∀ p∈S, Nat.Prime p ∧ p∣2^(d*t)+1 := by
  induction k with
  | zero => exact ⟨1,odd_one,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨t,ot,S,size,ok⟩ := ih
    obtain ⟨j,p,oj,prime,div,out⟩ := new_prime (Nat.mul_pos hd (odd_pos ot))
    have fresh : p∉S := fun mem ↦ out (ok p mem).2
    refine ⟨t*j,ot.mul oj,insert p S,by simp [fresh,size],?_⟩
    intro q mem
    rcases Finset.mem_insert.mp mem with rfl|rest
    · exact ⟨prime,by rwa [←Nat.mul_assoc]⟩
    · exact ⟨(ok q rest).1,by rw [←Nat.mul_assoc]; exact (ok q rest).2.trans (persists oj)⟩

/-- With M = 2^d + 1, raising the binary exponent by M^h lifts the entire
odd divisor M to the power h+1. The divisibility persists at all odd multiples. -/
theorem shift_block {d j : ℕ} (hd : 0 < d) (h : ℕ) (oj : Odd j) :
    (2^d+1)^(h+1) ∣ 2^(d*(2^d+1)^h*j)+1 := by
  apply dvd_trans _ (persists oj)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e prime pe
  by_cases ez : e=0
  · simp [ez]
  have pd := prime.dvd_of_dvd_pow ((dvd_pow_self p ez).trans pe)
  have eq := lift prime hd pd ((shift_odd hd).pow (n:=h))
  have same : emultiplicity p ((2^d+1)^(h+1)) = emultiplicity p (2^(d*(2^d+1)^h)+1) := by
    rw [eq,emultiplicity_pow prime.prime,emultiplicity_pow prime.prime]
    push_cast
    rw [add_mul,one_mul,add_comm]
  exact pow_dvd_iff_le_emultiplicity.mpr (same ▸ pow_dvd_iff_le_emultiplicity.mp pe)

/-- The odd factor in the unitary divisor sum at 2 divides the original integer. -/
private theorem shift_into_number {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (ap : 0 < n.factorization 2) :
    2^(n.factorization 2)+1 ∣ n := by
  have mem : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have term := Finset.dvd_prod_of_mem (fun q : ℕ ↦ 1+q^n.factorization q) mem
  apply (shift_odd ap).coprime_two_right.dvd_of_dvd_mul_left
  simpa only [Nat.add_comm 1] using term.trans (dvd_of_eq (prod_eq_two_mul perfect))

theorem unitary_block {n d j : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hd : 0 < d) (h : ℕ) (oj : Odd j) (a : n.factorization 2=d*(2^d+1)^h*j) :
    (2^d+1)^(h+1)∣n := by
  have ap : 0 < n.factorization 2 := by rw [a]; exact Nat.mul_pos (Nat.mul_pos hd (by positivity)) (odd_pos oj)
  have div := shift_into_number perfect ap
  rw [a] at div
  exact (shift_block hd h oj).trans div

/-- For an odd multiple of 4,718,610, four specific odd prime squares divide the number. -/
theorem four_squares {n j : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (oj : Odd j) (a : n.factorization 2=4718610*j) :
    5^2∣n ∧ 13^2∣n ∧ 37^2∣n ∧ 109^2∣n := by
  have block := unitary_block (d:=18) perfect (by decide) 1 oj a
  exact ⟨(by decide : 5^2∣(2^18+1)^2).trans block,(by decide : 13^2∣(2^18+1)^2).trans block,
    (by decide : 37^2∣(2^18+1)^2).trans block,(by decide : 109^2∣(2^18+1)^2).trans block⟩

/-- In every family of odd multiples of d, there is a subfamily forcing k specified
distinct odd primes, each to at least the power h, in the shifted power of two. -/
theorem shift_progression {d : ℕ} (hd : 0 < d) (k h : ℕ) :
    ∃ t : ℕ, Odd t ∧ ∃ S : Finset ℕ, S.card=k ∧
      ∀ p∈S, Nat.Prime p ∧ p≠2 ∧ ∀ j : ℕ, Odd j → p^h∣2^(d*t*j)+1 := by
  obtain ⟨t,ot,S,size,ok⟩ := many hd k
  let m := (2^(d*t)+1)^h
  have dt := Nat.mul_pos hd (odd_pos ot)
  have om : Odd m := (shift_odd dt).pow
  refine ⟨t*m,ot.mul om,S,size,?_⟩
  intro p mem
  obtain ⟨prime,div⟩ := ok p mem
  refine ⟨prime,odd_factor prime dt div,?_⟩
  intro j oj
  rw [←Nat.mul_assoc d t m]
  exact (pow_dvd_pow_of_dvd_of_le div (Nat.le_succ h)).trans (shift_block dt h oj)

/-- The prime powers divide the unitary perfect number itself throughout the subprogression. -/
theorem unitary_progression {d : ℕ} (hd : 0 < d) (k h : ℕ) :
    ∃ t : ℕ, Odd t ∧ ∃ S : Finset ℕ, S.card=k ∧ (∀ p∈S, Nat.Prime p ∧ p≠2) ∧
      ∀ n j : ℕ, Erdos1052.IsUnitaryPerfect n → Odd j → n.factorization 2=d*t*j →
        ∀ p∈S,p^h∣n := by
  obtain ⟨t,ot,S,size,ok⟩ := shift_progression hd k h
  refine ⟨t,ot,S,size,fun p mem ↦ ⟨(ok p mem).1,(ok p mem).2.1⟩,?_⟩
  intro n j perfect oj value p mem
  obtain ⟨prime,odd,force⟩ := ok p mem
  have ap : 0 < n.factorization 2 := value ▸ Nat.mul_pos (Nat.mul_pos hd (odd_pos ot)) (odd_pos oj)
  have shifted := shift_into_number perfect ap
  rw [value] at shifted
  exact (force j oj).trans shifted

end ForcedOddPowers
#print axioms ForcedOddPowers.shift_progression
#print axioms ForcedOddPowers.unitary_progression

#print axioms ForcedOddPowers.shift_block
#print axioms ForcedOddPowers.unitary_block
#print axioms ForcedOddPowers.four_squares
