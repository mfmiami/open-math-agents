import MissingPowerfulParts

/-! Count candidate powerful parts one exponent of five at a time. -/

namespace PowerfulValueCounts
open Finset PowerfulPartDensity

def column (T b : ℕ) : Finset ℕ :=
  let u := T/5^b
  if b=1 ∨ u=0 then ∅ else (range (u.log2+1)).erase 1

theorem mem_column {T a b : ℕ} : a∈column T b ↔ a≠1 ∧ b≠1 ∧ 2^a*5^b≤T := by
  let u := T/5^b
  have five : 0 < 5^b := by positivity
  have div : 2^a≤u ↔ 2^a*5^b≤T := Nat.le_div_iff_mul_le five
  by_cases bad : b=1 ∨ u=0
  · simp only [column,show b=1 ∨ T/5^b=0 from bad,if_true,notMem_empty,false_iff,not_and]
    intro _ hb h
    have empty := bad.resolve_left hb
    have pos : 0 < 2^a := by positivity
    have le := div.mpr h
    omega
  · have nz := fun eq ↦ bad (Or.inr eq)
    have nb := fun eq ↦ bad (Or.inl eq)
    simp only [column,if_neg (show ¬(b=1 ∨ T/5^b=0) from bad),mem_erase,mem_range,Nat.lt_succ_iff]
    change (a≠1 ∧ a≤u.log2) ↔ _
    rw [Nat.log2_eq_log_two,Nat.le_log_iff_pow_le (by decide : 1<2) nz]
    exact and_congr_right (fun _ ↦ ⟨fun le ↦ ⟨nb,div.mp le⟩,fun h ↦ div.mpr h.2⟩)

def countColumn (T b : ℕ) :=
  let u := T/5^b
  if b=1 ∨ u=0 then 0 else if u.log2=0 then 1 else u.log2

theorem column_card (T b : ℕ) : (column T b).card=countColumn T b := by
  dsimp only [column,countColumn]
  split
  · rfl
  · by_cases eq : (T/5^b).log2=0
    · simp [eq]
    · rw [if_neg eq,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
      omega

theorem total (T : ℕ) : (powerfulValues T).card=∑ b∈range (width T),countColumn T b := by
  rw [candidate_count]
  have maps : ∀ p∈candidates T, p.2∈range (width T) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro b _
  have eq : (candidates T).filter (fun p ↦ p.2=b)=column T b ×ˢ {b} := by
    ext p
    obtain ⟨a,c⟩ := p
    simp only [candidates,mem_filter,mem_region,value,mem_product,mem_singleton,mem_column]
    constructor <;> rintro ⟨l,rfl⟩ <;> tauto
  rw [eq,card_product,card_singleton,mul_one,column_card]

theorem googol : (powerfulValues (10^100)).card=23530 := by
  rw [total]
  decide +kernel

end PowerfulValueCounts
#print axioms PowerfulValueCounts.total
#print axioms PowerfulValueCounts.googol
