import OddComponentCoordinates
import OddComponent01To10
import OddComponent11To16
import OddComponent17To25
import OddComponent26To32
import OddComponent33To40

/-! Exact classification for binary valuation at most forty and at most one repeated odd prime. -/
namespace SingleOddComponent
open PrimeCoordinates Finset
open OMA.R_Erdos1052_erdos_1052_R1

private theorem bounded {n a r b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*r^b)
    (pr : r.Prime) (odd : r≠2) (ap : 0 < a) (limit : a≤40) (big : 2≤b) : core n≤200000000 := by
  have st := OddComponentCoordinates.positive h same pr odd ap (by omega : 0 < b)
  rw [same]
  interval_cases a
  · exact OddComponent01To10.bound1 pr big st
  · exact OddComponent01To10.bound2 pr big st
  · exact OddComponent01To10.bound3 pr big st
  · exact OddComponent01To10.bound4 pr big st
  · exact OddComponent01To10.bound5 pr big st
  · exact OddComponent01To10.bound6 pr big st
  · exact OddComponent01To10.bound7 pr big st
  · exact OddComponent01To10.bound8 pr big st
  · exact OddComponent01To10.bound9 pr big st
  · exact OddComponent01To10.bound10 pr big st
  · exact OddComponent11To16.bound11 pr big st
  · exact OddComponent11To16.bound12 pr big st
  · exact OddComponent11To16.bound13 pr big st
  · exact OddComponent11To16.bound14 pr big st
  · exact OddComponent11To16.bound15 pr big st
  · exact OddComponent11To16.bound16 pr big st
  · exact OddComponent17To25.bound17 pr big st
  · exact OddComponent17To25.bound18 pr big st
  · exact OddComponent17To25.bound19 pr big st
  · exact OddComponent17To25.bound20 pr big st
  · exact OddComponent17To25.bound21 pr big st
  · exact OddComponent17To25.bound22 pr big st
  · exact OddComponent17To25.bound23 pr big st
  · exact OddComponent17To25.bound24 pr big st
  · exact OddComponent17To25.bound25 pr big st
  · exact OddComponent26To32.bound26 pr big st
  · exact OddComponent26To32.bound27 pr big st
  · exact OddComponent26To32.bound28 pr big st
  · exact OddComponent26To32.bound29 pr big st
  · exact OddComponent26To32.bound30 pr big st
  · exact OddComponent26To32.bound31 pr big st
  · exact OddComponent26To32.bound32 pr big st
  · exact OddComponent33To40.bound33 pr big st
  · exact OddComponent33To40.bound34 pr big st
  · exact OddComponent33To40.bound35 pr big st
  · exact OddComponent33To40.bound36 pr big st
  · exact OddComponent33To40.bound37 pr big st
  · exact OddComponent33To40.bound38 pr big st
  · exact OddComponent33To40.bound39 pr big st
  · exact OddComponent33To40.bound40 pr big st

theorem classification (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧
    ∃ a≤40, ∃ r : ℕ, r.Prime ∧ r≠2 ∧ ∃ b : ℕ, core n=2^a*r^b) ↔ n∈CoreBound200000000.known := by
  constructor
  · rintro ⟨h,a,ha,r,pr,odd,b,same⟩
    by_cases az : a=0
    · have no : ¬32∣core n := by
        rw [same,az,pow_zero,one_mul]
        intro dv
        have two := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2∣32).trans dv)
        exact odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp two).symm
      exact CoreRows.small_core no (by decide) (by decide) (by decide) h rfl
    by_cases bz : b=0
    · have mem := (GoogolClassification.rectangle n).mp ⟨h,a,by omega,0,by decide,by simpa [bz] using same⟩
      simp only [GoogolClassification.known,CoreBound200000000.known,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
      tauto
    by_cases bone : b=1
    · have eq := (OddComponentCoordinates.coordinates (a:=a) (b:=b) pr odd).2
      exact (OddComponentCoordinates.core_exponent (n:=n) (p:=r) (by rw [same,eq,bone])).elim
    exact (CoreBound200000000.classification n).mp ⟨h,bounded h same pr odd (by omega) ha (by omega)⟩
  · intro mem
    have h := ((CoreBound200000000.classification n).mpr mem).1
    have vals := CoreBound200000000.powerful_parts
    simp only [CoreBound200000000.known,List.map_cons,List.map_nil,List.cons.injEq,and_true] at vals
    simp only [CoreBound200000000.known,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨h,0,by decide,3,by decide,by decide,0,vals.1⟩
    · exact ⟨h,2,by decide,3,by decide,by decide,0,vals.2.1⟩
    · exact ⟨h,0,by decide,3,by decide,by decide,2,vals.2.2.1⟩
    · exact ⟨h,6,by decide,3,by decide,by decide,0,vals.2.2.2.1⟩
    · exact ⟨h,18,by decide,5,by decide,by decide,4,vals.2.2.2.2⟩

/-- A direct version using the prime factorization of the number itself. -/
theorem by_factorization (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2≤40 ∧
    ((repeated n).erase 2).card≤1) ↔ n∈CoreBound200000000.known := by
  constructor
  · rintro ⟨h,small,few⟩
    exact (classification n).mp ⟨h,OddComponentCoordinates.represent small few⟩
  · intro mem
    obtain ⟨h,a,ha,r,pr,odd,b,same⟩ := (classification n).mpr mem
    have two := (OddComponentCoordinates.coordinates (a:=a) (b:=b) pr odd).1
    have cap : n.factorization 2≤40 := by
      by_contra! large
      have pf : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
      have rpt : 2∈repeated n := mem_filter.mpr ⟨pf,by omega⟩
      have f := factorization_ppart (repeated_sub n) 2
      change (core n).factorization 2=_ at f
      rw [same,two,if_pos rpt] at f
      omega
    have sub : (repeated n).erase 2 ⊆ {r} := by
      intro p hp
      obtain ⟨ne,member⟩ := mem_erase.mp hp
      have prime := Nat.prime_of_mem_primeFactors (repeated_sub n member)
      have pf := primeFactors_ppart (repeated_sub n)
      change (core n).primeFactors=repeated n at pf
      have coreMember : p∈(core n).primeFactors := by rwa [pf]
      have dv := Nat.dvd_of_mem_primeFactors coreMember
      rw [same] at dv
      rcases prime.dvd_mul.mp dv with t|t
      · exact (ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow t))).elim
      · exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq prime pr).mp (prime.dvd_of_dvd_pow t))
    exact ⟨h,cap,by simpa only [card_singleton] using card_le_card sub⟩

theorem further_example {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉CoreBound200000000.known) :
    41≤n.factorization 2 ∨ 2≤((repeated n).erase 2).card := by
  by_contra! both
  exact new ((by_factorization n).mp ⟨h,by omega,by omega⟩)

/-- Divisibility alternative for any unitary perfect number outside the known five. -/
theorem prime_squares {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : n∉CoreBound200000000.known) :
    2^41∣n ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧ p^2∣n ∧ q^2∣n := by
  rcases further_example h new with cap|many
  · exact Or.inl ((Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mpr cap)
  · obtain ⟨p,hp,q,hq,diff⟩ := Finset.one_lt_card.mp many
    have data {t : ℕ} (ht : t∈(repeated n).erase 2) : t.Prime ∧ t≠2 ∧ t^2∣n := by
      obtain ⟨odd,rep⟩ := mem_erase.mp ht
      obtain ⟨mem,ne⟩ := mem_filter.mp rep
      have pr := Nat.prime_of_mem_primeFactors mem
      have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      exact ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
    obtain ⟨pp,po,ps⟩ := data hp
    obtain ⟨qp,qo,qs⟩ := data hq
    exact Or.inr ⟨p,q,pp,qp,po,qo,diff,ps,qs⟩

end SingleOddComponent
#print axioms SingleOddComponent.classification
#print axioms SingleOddComponent.by_factorization
#print axioms SingleOddComponent.further_example

#print axioms SingleOddComponent.prime_squares
