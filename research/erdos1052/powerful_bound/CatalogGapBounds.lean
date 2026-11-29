import RepeatedExponentCatalog

/-! The smallest window guaranteed to meet each square threshold in the exponent catalog. -/
namespace CatalogGapBounds
open RepeatedPrimeTraces RepeatedExponentCatalog

structure SharpWindow (k width : ℕ) : Prop where
  hit : ∀ S, ∃ i < width, k ≤ score entries (S+i)
  gap : ∃ S, ∀ i < width-1, score entries (S+i) < k

private theorem seed_le {d k : ℕ} (xs : List Entry) (mem : (d,k) ∈ xs) {a : ℕ}
    (rem : a % (2*d) = d) : k ≤ score xs a := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨v,s⟩ := x
    rcases List.mem_cons.mp mem with eq | inside
    · cases eq
      simp [score,rem]
    · exact (ih inside).trans (le_max_right _ _)

private theorem hit_window {d k : ℕ} (dp : 0 < d) (mem : (d,k) ∈ entries) (S : ℕ) :
    ∃ i < 2*d, k ≤ score entries (S+i) := by
  have rem := Nat.div_add_mod S (2*d)
  have small := Nat.mod_lt S (show 0 < 2*d by omega)
  have lt : d < 2*d := by omega
  by_cases before : S % (2*d) ≤ d
  · let i := d - S % (2*d)
    have eq : S+i=(2*d)*(S/(2*d))+d := by dsimp [i]; omega
    refine ⟨i,by dsimp [i]; omega,seed_le _ mem ?_⟩
    rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lt]
  · let i := 2*d + d - S % (2*d)
    have eq : S+i=(2*d)*(S/(2*d)+1)+d := by rw [Nat.mul_succ]; dsimp [i]; omega
    refine ⟨i,by dsimp [i]; omega,seed_le _ mem ?_⟩
    rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lt]

/-- The last residue at or before S must precede S, with the next at or after S+length. -/
private def clear (k S length : ℕ) (r : Entry) : Bool :=
  let d := r.1
  let last := (2*d)*((S-d)/(2*d))+d
  decide (r.2 < k ∨ (last < S ∧ S+length ≤ last+2*d))

private theorem below {k S length i : ℕ} (kp : 0 < k) (hi : i < length)
    (xs : List Entry) (ok : xs.all (clear k S length)=true) : score xs (S+i) < k := by
  induction xs with
  | nil => exact kp
  | cons x xs ih =>
    obtain ⟨d,s⟩ := x
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    apply max_lt _ (ih tail)
    by_cases trigger : (S+i)%(2*d)=d
    · rw [if_pos trigger]
      rcases of_decide_eq_true head with weak | bounds
      · exact weak
      · let q := (S-d)/(2*d)
        change (2*d)*q+d < S ∧ S+length ≤ (2*d)*q+d+2*d at bounds
        have h := Nat.div_add_mod (S+i) (2*d)
        rw [trigger] at h
        have after : q < (S+i)/(2*d) := by
          by_contra! before
          have cmp := Nat.mul_le_mul_left (2*d) before
          omega
        have cmp := Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt after)
        rw [Nat.mul_succ] at cmp
        omega
    · rw [if_neg trigger]; exact kp

private theorem certify {k d : ℕ} (S : ℕ) (kp : 0 < k) (dp : 0 < d)
    (mem : (d,k) ∈ entries) (ok : entries.all (clear k S (2*d-1))=true) :
    SharpWindow k (2*d) :=
  ⟨hit_window dp mem,⟨S,fun _ hi ↦ below kp hi _ ok⟩⟩

theorem three : SharpWindow 3 48 :=
  certify (d:=24) 1400850222386981965602707792087977 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem four : SharpWindow 4 84 :=
  certify (d:=42) 407123362631030245159 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem five : SharpWindow 5 144 :=
  certify (d:=72) 156852135039529 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem six : SharpWindow 6 180 :=
  certify (d:=90) 15031 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem seven : SharpWindow 7 252 :=
  certify (d:=126) 6931 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem eight : SharpWindow 8 756 :=
  certify (d:=378) 379 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end CatalogGapBounds
#print axioms CatalogGapBounds.three
#print axioms CatalogGapBounds.four
#print axioms CatalogGapBounds.five
#print axioms CatalogGapBounds.six
#print axioms CatalogGapBounds.seven
#print axioms CatalogGapBounds.eight
