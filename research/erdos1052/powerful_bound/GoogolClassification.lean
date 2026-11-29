import FiniteAxisTable
import PowerfulValueCounts
import FiveFamily

/-! Exact classification of two-and-five powerful parts in a finite rectangle and by size. -/

set_option exponentiation.threshold 1024

namespace GoogolClassification
open Finset PrimeCoordinates AxisCollisionCertificates PowerfulPartDensity

private theorem scan {limit x : ℕ} {test : ℕ → Bool} {small : List ℕ}
    (ok : (List.range (limit+1)).all (fun e ↦ !test e || small.contains e)=true)
    (le : x≤limit) (pass : test x=true) : x∈small := by
  have out := List.all_eq_true.mp ok x (List.mem_range.mpr (by omega))
  simpa only [pass,Bool.not_true,Bool.false_or,List.contains_iff_mem] using out

theorem binary_axis {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) (le : a≤340) :
    a∈([0,1,2,6,10,18,22] : List ℕ) := by
  have pass := passes_sound h same (z:=2) (x:=a) (Or.inl rfl) rfl _ CoupledTable.two_ok _ FiniteAxisTable.two_ok
  exact scan FiniteAxisTable.two_scan le pass

theorem five_axis {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) (le : b≤150) :
    b∈([0,1,2,4] : List ℕ) := by
  have pass := passes_sound h same (z:=5) (x:=b) (Or.inr rfl) rfl _ CoupledTable.five_ok _ FiniteAxisTable.five_ok
  exact scan FiniteAxisTable.five_scan le pass

def known : List ℕ := [6,60,87360,146361946186458562560000]

theorem rectangle (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ∧ (∃ a≤340, ∃ b≤150, core n=2^a*5^b) ↔ n∈known := by
  constructor
  · rintro ⟨h,a,ha,b,hb,same⟩
    have aok := binary_axis h same ha
    have bok := five_axis h same hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at aok bok
    exact (FiveFamily.classification n).mp ⟨h,a,by omega,b,by omega,same⟩
  · intro mem
    obtain ⟨h,a,ha,b,hb,same⟩ := (FiveFamily.classification n).mpr mem
    exact ⟨h,a,by omega,b,by omega,same⟩

theorem by_size {T n : ℕ} (cap : T < 2^341) : n∈numbers T ↔ n∈known ∧ core n≤T := by
  constructor
  · intro hn
    obtain ⟨h,le,a,b,eq⟩ := mem_numbers.mp hn
    have bound : 2^a*5^b < 2^341 := eq ▸ le.trans_lt cap
    have small (x k z : ℕ) (one : 0<z) (upper : z^x<z^(k+1)) : x≤k := by
      by_contra! gt
      exact (not_le_of_gt upper) (Nat.pow_le_pow_right one gt)
    have ax := (Nat.le_mul_of_pos_right (2^a) (by positivity : 0<5^b)).trans_lt bound
    have by' := (Nat.le_mul_of_pos_left (5^b) (by positivity : 0<2^a)).trans_lt
      (bound.trans_le (by decide +kernel : 2^341≤5^151))
    exact ⟨(rectangle n).mp ⟨h,a,small a 340 2 (by decide) ax,b,small b 150 5 (by decide) by',eq⟩,le⟩
  · rintro ⟨mem,le⟩
    obtain ⟨h,a,_,b,_,eq⟩ := (rectangle n).mpr mem
    exact mem_numbers.mpr ⟨h,le,a,b,eq⟩

theorem googol_set : numbers (10^100)=known.toFinset := by
  ext n
  rw [by_size (by decide +kernel),List.mem_toFinset]
  refine and_iff_left_of_imp ?_
  intro mem
  have v := CoreBound200000000.powerful_parts
  simp only [CoreBound200000000.known,List.map_cons,List.map_nil,List.cons.injEq,and_true] at v
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · rw [v.1]; decide
  · rw [v.2.1]; decide
  · rw [v.2.2.2.1]; decide
  · rw [v.2.2.2.2]; decide

theorem googol_missing : (missing (10^100)).card=23526 := by
  have sub (T : ℕ) : (numbers T).image core ⊆ powerfulValues T := by
    rintro A mem
    obtain ⟨n,hn,rfl⟩ := mem_image.mp mem
    exact core_mem_values hn
  rw [missing,card_sdiff_of_subset (sub _),distinct_cores,PowerfulValueCounts.googol,googol_set]
  decide +kernel

end GoogolClassification
#print axioms GoogolClassification.binary_axis
#print axioms GoogolClassification.five_axis
#print axioms GoogolClassification.rectangle
#print axioms GoogolClassification.by_size
#print axioms GoogolClassification.googol_missing
