import RepeatedTraces3
import RepeatedTraces4
import RepeatedTraces5
import RepeatedTraces6
import RepeatedTraces7
import RepeatedTraces8

/-! The number of distinct odd prime squares required at a given binary exponent. -/
namespace RepeatedExponentCatalog
open RepeatedPrimeTraces

def entries := RepeatedTraces3.entries ++ RepeatedTraces4.entries ++ RepeatedTraces5.entries ++
  RepeatedTraces6.entries ++ RepeatedTraces7.entries ++ RepeatedTraces8.entries

theorem verified : Verified entries :=
  append (append (append (append (append RepeatedTraces3.checked RepeatedTraces4.checked)
    RepeatedTraces5.checked) RepeatedTraces6.checked) RepeatedTraces7.checked) RepeatedTraces8.checked

theorem required {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    score entries (n.factorization 2)≤(oddRepeated n).card := score_sound h entries verified

theorem concrete {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rem : n.factorization 2%48=24) :
    (7^2∣n ∨ 97^2∣n) ∧ (3^2∣n ∨ 11^2∣n ∨ 43^2∣n ∨ 257^2∣n) ∧
    (13^2∣n ∨ 337^2∣n ∨ 673^2∣n) := by
  have one : [97,7,7]∈RepeatedTraces3.rows24 := by decide
  have two : [257,3,43,11,3]∈RepeatedTraces3.rows24 := by decide
  have three : [673,337,13,13]∈RepeatedTraces3.rows24 := by decide
  have witness (ps : List ℕ) (mem : ps∈RepeatedTraces3.rows24) : ∃ p∈ps,p^2∣n := by
    obtain ⟨pr,ok⟩ := RepeatedTraces3.valid24 ps mem
    obtain ⟨p,pm,rep⟩ := hit h (by decide : 2≤24) rfl rem ps pr ok
    exact ⟨p,pm,((member h).mp rep).2.2⟩
  obtain ⟨p,hp,sp⟩ := witness _ one
  obtain ⟨q,hq,sq⟩ := witness _ two
  obtain ⟨r,hr,sr⟩ := witness _ three
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq hr
  exact ⟨by rcases hp with rfl|rfl|rfl <;> tauto,
         by rcases hq with rfl|rfl|rfl|rfl|rfl <;> tauto,
         by rcases hr with rfl|rfl|rfl|rfl <;> tauto⟩

theorem eight {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rem : n.factorization 2%756=378) :
    8≤(oddRepeated n).card := RepeatedTraces8.bound378 n h rem

end RepeatedExponentCatalog
#print axioms RepeatedExponentCatalog.required
#print axioms RepeatedExponentCatalog.concrete
#print axioms RepeatedExponentCatalog.eight
