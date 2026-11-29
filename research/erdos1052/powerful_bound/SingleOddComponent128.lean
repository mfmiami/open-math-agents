import SingleOddComponent
import ForcedOddPowers
import OddComponent41To50
import OddComponent51To60
import OddComponent61To70
import OddComponent71To80
import OddComponent81To90
import OddComponent91To100
import OddComponent101To110
import OddComponent111To120
import OddComponent121To128

/-! The exact classification with at most one repeated odd prime through binary valuation 128. -/
namespace SingleOddComponent128
open Finset PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

set_option maxHeartbeats 2000000 in
private theorem upper {n a r b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*r^b)
    (pr : r.Prime) (odd : r≠2) (lo : 41≤a) (hi : a≤128) (big : 2≤b) : core n≤200000000 := by
  have st := OddComponentCoordinates.positive h same pr odd (by omega : 0<a) (by omega : 0<b)
  rw [same]
  interval_cases a
  · exact OddComponent41To50.bound41 pr big st
  · exact OddComponent41To50.bound42 pr big st
  · exact OddComponent41To50.bound43 pr big st
  · exact OddComponent41To50.bound44 pr big st
  · exact OddComponent41To50.bound45 pr big st
  · exact OddComponent41To50.bound46 pr big st
  · exact OddComponent41To50.bound47 pr big st
  · exact OddComponent41To50.bound48 pr big st
  · exact OddComponent41To50.bound49 pr big st
  · exact OddComponent41To50.bound50 pr big st
  · exact OddComponent51To60.bound51 pr big st
  · exact OddComponent51To60.bound52 pr big st
  · exact OddComponent51To60.bound53 pr big st
  · exact OddComponent51To60.bound54 pr big st
  · exact OddComponent51To60.bound55 pr big st
  · exact OddComponent51To60.bound56 pr big st
  · exact OddComponent51To60.bound57 pr big st
  · exact OddComponent51To60.bound58 pr big st
  · exact OddComponent51To60.bound59 pr big st
  · exact OddComponent51To60.bound60 pr big st
  · exact OddComponent61To70.bound61 pr big st
  · exact OddComponent61To70.bound62 pr big st
  · exact OddComponent61To70.bound63 pr big st
  · exact OddComponent61To70.bound64 pr big st
  · exact OddComponent61To70.bound65 pr big st
  · exact OddComponent61To70.bound66 pr big st
  · exact OddComponent61To70.bound67 pr big st
  · exact OddComponent61To70.bound68 pr big st
  · exact OddComponent61To70.bound69 pr big st
  · exact OddComponent61To70.bound70 pr big st
  · exact OddComponent71To80.bound71 pr big st
  · exact OddComponent71To80.bound72 pr big st
  · exact OddComponent71To80.bound73 pr big st
  · exact OddComponent71To80.bound74 pr big st
  · exact OddComponent71To80.bound75 pr big st
  · exact OddComponent71To80.bound76 pr big st
  · exact OddComponent71To80.bound77 pr big st
  · exact OddComponent71To80.bound78 pr big st
  · exact OddComponent71To80.bound79 pr big st
  · exact OddComponent71To80.bound80 pr big st
  · exact OddComponent81To90.bound81 pr big st
  · exact OddComponent81To90.bound82 pr big st
  · exact OddComponent81To90.bound83 pr big st
  · exact OddComponent81To90.bound84 pr big st
  · exact OddComponent81To90.bound85 pr big st
  · exact OddComponent81To90.bound86 pr big st
  · exact OddComponent81To90.bound87 pr big st
  · exact OddComponent81To90.bound88 pr big st
  · exact OddComponent81To90.bound89 pr big st
  · exact OddComponent81To90.bound90 pr big st
  · exact OddComponent91To100.bound91 pr big st
  · exact OddComponent91To100.bound92 pr big st
  · exact OddComponent91To100.bound93 pr big st
  · exact OddComponent91To100.bound94 pr big st
  · exact OddComponent91To100.bound95 pr big st
  · exact OddComponent91To100.bound96 pr big st
  · exact OddComponent91To100.bound97 pr big st
  · exact OddComponent91To100.bound98 pr big st
  · exact OddComponent91To100.bound99 pr big st
  · exact OddComponent91To100.bound100 pr big st
  · exact OddComponent101To110.bound101 pr big st
  · exact OddComponent101To110.bound102 pr big st
  · exact OddComponent101To110.bound103 pr big st
  · exact OddComponent101To110.bound104 pr big st
  · exact OddComponent101To110.bound105 pr big st
  · exact OddComponent101To110.bound106 pr big st
  · exact OddComponent101To110.bound107 pr big st
  · exact OddComponent101To110.bound108 pr big st
  · exact OddComponent101To110.bound109 pr big st
  · exact OddComponent101To110.bound110 pr big st
  · exact OddComponent111To120.bound111 pr big st
  · exact OddComponent111To120.bound112 pr big st
  · exact OddComponent111To120.bound113 pr big st
  · exact OddComponent111To120.bound114 pr big st
  · exact OddComponent111To120.bound115 pr big st
  · exact OddComponent111To120.bound116 pr big st
  · exact OddComponent111To120.bound117 pr big st
  · exact OddComponent111To120.bound118 pr big st
  · exact OddComponent111To120.bound119 pr big st
  · exact OddComponent111To120.bound120 pr big st
  · exact OddComponent121To128.bound121 pr big st
  · exact OddComponent121To128.bound122 pr big st
  · exact OddComponent121To128.bound123 pr big st
  · exact OddComponent121To128.bound124 pr big st
  · exact OddComponent121To128.bound125 pr big st
  · exact OddComponent121To128.bound126 pr big st
  · exact OddComponent121To128.bound127 pr big st
  · exact OddComponent121To128.bound128 pr big st

theorem classification (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧
    ∃ a≤128, ∃ r : ℕ, r.Prime ∧ r≠2 ∧ ∃ b : ℕ, core n=2^a*r^b) ↔ n∈CoreBound200000000.known := by
  constructor
  · rintro ⟨h,a,ha,r,pr,odd,b,same⟩
    by_cases low : a≤40
    · exact (SingleOddComponent.classification n).mp ⟨h,a,low,r,pr,odd,b,same⟩
    by_cases zero : b=0
    · have mem := (GoogolClassification.rectangle n).mp ⟨h,a,by omega,0,by decide,by simpa [zero] using same⟩
      simp only [GoogolClassification.known,CoreBound200000000.known,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      tauto
    by_cases one : b=1
    · have coord := (OddComponentCoordinates.coordinates (a:=a) (b:=b) pr odd).2
      exact (OddComponentCoordinates.core_exponent (n:=n) (p:=r) (by rw [same,coord,one])).elim
    exact (CoreBound200000000.classification n).mp ⟨h,upper h same pr odd (by omega) ha (by omega)⟩
  · intro known
    obtain ⟨h,a,cap,rest⟩ := (SingleOddComponent.classification n).mpr known
    exact ⟨h,a,by omega,rest⟩

theorem by_factorization (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2≤128 ∧
    ((repeated n).erase 2).card≤1) ↔ n∈CoreBound200000000.known := by
  constructor
  · rintro ⟨h,cap,few⟩
    exact (classification n).mp ⟨h,OddComponentCoordinates.represent cap few⟩
  · intro known
    obtain ⟨h,cap,few⟩ := (SingleOddComponent.by_factorization n).mpr known
    exact ⟨h,by omega,few⟩

theorem prime_squares {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉CoreBound200000000.known) :
    2^129∣n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  by_cases high : 129≤n.factorization 2
  · exact Or.inl ((Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr high)
  have many : 1<((repeated n).erase 2).card := by
    by_contra! few
    exact new ((by_factorization n).mp ⟨h,by omega,few⟩)
  obtain ⟨p,hp,q,hq,diff⟩ := Finset.one_lt_card.mp many
  have data {t : ℕ} (ht : t∈(repeated n).erase 2) : t.Prime ∧ t≠2 ∧ t^2∣n := by
    obtain ⟨odd,rep⟩ := mem_erase.mp ht
    obtain ⟨mem,ne⟩ := mem_filter.mp rep
    have pr := Nat.prime_of_mem_primeFactors mem
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    exact ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  obtain ⟨pp,po,ps⟩ := data hp
  obtain ⟨qp,qo,qs⟩ := data hq
  exact Or.inr ⟨p,q,pp,qp,po,qo,diff,ps,qs⟩

/-- The odd divisor 2^a+1 turns the binary valuation bound into a bound on the entire number. -/
theorem size_lower_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉CoreBound200000000.known)
    (few : ((repeated n).erase 2).card≤1) : 2^129*(2^129+1)≤n := by
  let a := n.factorization 2
  have cap : 129≤a := by
    by_contra! low
    exact new ((by_factorization n).mp ⟨h,by change a≤128; omega,few⟩)
  have pos : 0<a := by omega
  have powDiv : 2^a∣n := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr le_rfl
  have shiftDiv : 2^a+1∣n := by
    simpa using ForcedOddPowers.unitary_block (d:=a) (j:=1) h pos 0 odd_one (by simp [a])
  have cop : (2^a).Coprime (2^a+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have left := Nat.pow_le_pow_right (by decide : 0<2) cap
  exact (Nat.mul_le_mul left (Nat.add_le_add_right left 1)).trans
    (Nat.le_of_dvd h.2 (cop.mul_dvd_of_dvd_of_dvd powDiv shiftDiv))

end SingleOddComponent128
#print axioms SingleOddComponent128.classification
#print axioms SingleOddComponent128.by_factorization
#print axioms SingleOddComponent128.prime_squares

#print axioms SingleOddComponent128.size_lower_bound
