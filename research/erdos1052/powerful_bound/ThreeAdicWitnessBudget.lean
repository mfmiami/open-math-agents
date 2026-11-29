import BoundedWitnessDensity
import Mathlib.NumberTheory.Multiplicity

/-! A 3-adic count for indexed prime divisors of odd exponents in unitary perfect numbers. -/
namespace ThreeAdicWitnessBudget
open Finset ExponentWitnesses PrimeQuotients Filter Topology
open OMA.R_Erdos1052_erdos_1052_R1

def oddSources (n z : ℕ) := n.primeFactors.filter (fun r ↦ r≠z ∧ r%6=5 ∧ Odd (n.factorization r))

private theorem source_count {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (zm : z%3=2) (zo : Odd (n.factorization z)) :
    (badDivisors (n.factorization z)).card ≤ (witnesses n z).card + (oddSources n z).card := by
  classical
  have sub : badDivisors (n.factorization z) ⊆ ((witnesses n z) ∪ (oddSources n z)).image (index z) := by
    intro d hd
    obtain ⟨r,mem,diff,res,idx,_,_⟩ := candidate h zm zo hd
    apply mem_image.mpr
    refine ⟨r,?_,idx⟩
    rcases Nat.even_or_odd (n.factorization r) with ev|od
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,diff,res,ev⟩ : r∈witnesses n z)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,diff,res,od⟩ : r∈oddSources n z)
  exact (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))

private theorem three_power {z e : ℕ} (res : z%3=2) (odd : Odd e) :
    3^(1+e.factorization 3)∣1+z^e := by
  have ne : e≠0 := by obtain ⟨j,rfl⟩ := odd; omega
  have div : 3∣z+1 := by omega
  have eq := Nat.emultiplicity_pow_add_pow Nat.prime_three (by decide : Odd 3) div (by omega : ¬3∣z) odd
  rw [one_pow,Nat.add_comm (z^e) 1] at eq
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [eq,Nat.cast_add,Nat.cast_one]
  have a := pow_dvd_iff_le_emultiplicity.mp (by simpa using div : 3^1∣z+1)
  have b := pow_dvd_iff_le_emultiplicity.mp ((Nat.prime_three.pow_dvd_iff_le_factorization ne).mpr le_rfl)
  exact add_le_add (by simpa using a) b

theorem budget {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (zm : z%3=2) (zo : Odd (n.factorization z)) :
    (badDivisors (n.factorization z)).card + 1 + (n.factorization z).factorization 3 ≤
      (witnesses n z).card + n.factorization 3 := by
  let O := oddSources n z
  have source : z∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    obtain ⟨j,hj⟩ := zo; omega
  have sub : O ⊆ n.primeFactors.erase z := by
    intro p hp
    obtain ⟨pf,ne,_,_⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨ne,pf⟩
  have factors : 3^O.card ∣ ∏ p∈n.primeFactors.erase z,(1+p^n.factorization p) := by
    apply dvd_trans (b:=∏ p∈O,(1+p^n.factorization p)) _ (Finset.prod_dvd_prod_of_subset O _ _ sub)
    rw [←Finset.prod_const (s:=O) 3]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨_,_,res,od⟩ := mem_filter.mp hp
    exact (dvd_pow_self 3 (by omega : 1+(n.factorization p).factorization 3≠0)).trans (three_power (by omega) od)
  have both := Nat.mul_dvd_mul (three_power zm zo) factors
  rw [←pow_add,Finset.mul_prod_erase n.primeFactors (fun p : ℕ ↦ 1+p^n.factorization p) source,prod_eq_two_mul h] at both
  have cop := (by decide : Nat.Coprime 3 2).pow_left (1+(n.factorization z).factorization 3+O.card)
  have cap := (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp (cop.dvd_of_dvd_mul_left both)
  have count := source_count h zm zo
  change _ ≤ _ + O.card at count
  omega

private theorem witness_subset (n z : ℕ) : witnesses n z ⊆ (PrimeCoordinates.repeated n).erase 2 := by
  intro p hp
  obtain ⟨pf,_,res,even⟩ := mem_filter.mp hp
  obtain ⟨j,hj⟩ := even
  exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨pf,by omega⟩⟩

/-- If only two odd primes can repeat, the number of indexed divisors of an odd binary
exponent yields a lower bound on the multiplicity of 3 in n. -/
theorem two_repeated {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2))
    (few : ((PrimeCoordinates.repeated n).erase 2).card≤2) (many : 3≤(badDivisors (n.factorization 2)).card) :
    3^((badDivisors (n.factorization 2)).card+(n.factorization 2).factorization 3) ∣ n := by
  have bound := budget h (by decide : 2%3=2) odd
  have sub := witness_subset n 2
  have count := card_le_card sub
  have high : 2≤n.factorization 3 := by omega
  have pf : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have rep : 3∈(PrimeCoordinates.repeated n).erase 2 := mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨pf,by omega⟩⟩
  have stricter : witnesses n 2 ⊆ ((PrimeCoordinates.repeated n).erase 2).erase 3 := by
    intro p mem
    have res := (mem_filter.mp mem).2.2.1
    exact mem_erase.mpr ⟨by omega,sub mem⟩
  have cap := card_le_card stricter
  rw [card_erase_of_mem rep] at cap
  exact (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)

noncomputable def exceptional (K H N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun e ↦ Odd e ∧ ∃ n z, Erdos1052.IsUnitaryPerfect n ∧ z%3=2 ∧
    n.factorization z=e ∧ ((PrimeCoordinates.repeated n).erase 2).card≤K ∧ ¬3^H∣n)

theorem density_zero (K H : ℕ) : Tendsto (fun N : ℕ ↦ ((exceptional K H N).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  apply squeeze_zero (fun _ ↦ by positivity) _ (BoundedWitnessDensity.zero_density (K+H))
  intro N
  have sub : exceptional K H N ⊆ (range N).filter (BoundedWitnessDensity.few (K+H)) := by
    intro e mem
    obtain ⟨rng,od,n,z,h,zm,rfl,few,cut⟩ := mem_filter.mp mem
    have count := budget h zm od
    have wl := (card_le_card (witness_subset n z)).trans few
    have cap : ¬H≤n.factorization 3 := fun t ↦ cut ((Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr t)
    have ne : n.factorization z≠0 := by obtain ⟨j,hj⟩ := od; omega
    exact mem_filter.mpr ⟨rng,ne,by omega⟩
  have b := card_le_card sub
  have le : (exceptional K H N).card≤BoundedWitnessDensity.count (K+H) N := by
    rwa [BoundedWitnessDensity.count,Nat.count_eq_card_filter_range]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

end ThreeAdicWitnessBudget
#print axioms ThreeAdicWitnessBudget.budget
#print axioms ThreeAdicWitnessBudget.two_repeated
#print axioms ThreeAdicWitnessBudget.density_zero
