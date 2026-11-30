import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R1

/-! Reduce six-variable Schanuel to the case off the rational span of the
exponential period and a five-variable problem over that period.
An algebraically independent family of inputs or exponentials already gives
the required lower bound, so those cases are omitted from the first hypothesis.

Credit: @mfmiami
-/

namespace OMA.R_Erdos967_erdos_967_variants_two_three_five_R1_H1_R1

open Set IntermediateField

/-- Six inputs independent together with the period, with polynomial relations
among the inputs and among their exponentials. -/
def H1 : Prop := ∀ z : Fin 6 → ℂ,
    LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) z) →
    ¬ AlgebraicIndependent ℚ z → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ z) →
    (6 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (range z ∪ range (Complex.exp ∘ z)))

/-- Five inputs independent together with the period. The period is a generator
of the field, and its exponential equals one. -/
def H2 : Prop := ∀ w : Fin 5 → ℂ,
    LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) w) →
    (6 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ
      (insert (2 * Real.pi * Complex.I : ℂ) (range w ∪ range (Complex.exp ∘ w))))

lemma independent_lower_bound {x : Fin 6 → ℂ} {S : Set ℂ} (h : AlgebraicIndependent ℚ x)
    (hx : range x ⊆ S) : (6 : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ S) := by
  let K := adjoin ℚ S
  let y : Fin 6 → K := fun i => ⟨x i, subset_adjoin ℚ S (hx ⟨i, rfl⟩)⟩
  have hy : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp K.val h
  simpa using hy.cardinalMk_le_trdeg

/-- Exchange a nonzero vector in the span for an input with nonzero coefficient. -/
lemma exchange_period {z : Fin 6 → ℂ} (hz : LinearIndependent ℚ z)
    {u : ℂ} (hu : u ≠ 0) (hs : u ∈ Submodule.span ℚ (range z)) :
    ∃ j : Fin 6, LinearIndependent ℚ (Fin.cons u (z ∘ j.succAbove)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hs
  have hne : ∃ j, c j ≠ 0 := by
    by_contra! hall
    exact hu (by simpa [hall] using hc.symm)
  obtain ⟨j, hj⟩ := hne
  refine ⟨j, linearIndependent_finCons.mpr ⟨hz.comp _ j.succAbove_right_injective, ?_⟩⟩
  intro hin
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hin
  let e : Fin 6 → ℚ := j.insertNth 0 d
  have he : ∑ i, e i • z i = u := by
    rw [Fin.sum_univ_succAbove _ j]
    simpa [e, Function.comp_def] using hd
  have heq := Fintype.linearIndependent_iffₛ.mp hz c e (hc.trans he.symm) j
  exact hj (by simpa [e] using heq)

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_two_three_five_R1.H1 := by
  intro hoff hon z hz
  let u : ℂ := 2 * Real.pi * Complex.I
  let S := range z ∪ range (Complex.exp ∘ z)
  by_cases ha : AlgebraicIndependent ℚ z
  · exact independent_lower_bound ha (fun _ h => Or.inl h)
  by_cases hb : AlgebraicIndependent ℚ (Complex.exp ∘ z)
  · exact independent_lower_bound hb (fun _ h => Or.inr h)
  by_cases hs : u ∈ Submodule.span ℚ (range z)
  · have hu : u ≠ 0 := by
      dsimp [u]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    obtain ⟨j, hj⟩ := exchange_period hz hu hs
    let w := z ∘ j.succAbove
    have hspan : Submodule.span ℚ (range z) ≤ (adjoin ℚ S).toSubalgebra.toSubmodule := by
      apply Submodule.span_le.mpr
      exact fun _ h => subset_adjoin ℚ S (Or.inl h)
    have hincl : adjoin ℚ (insert u (range w ∪ range (Complex.exp ∘ w))) ≤ adjoin ℚ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro a (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hspan hs
      · exact subset_adjoin ℚ S (Or.inl ⟨j.succAbove i, rfl⟩)
      · exact subset_adjoin ℚ S (Or.inr ⟨j.succAbove i, rfl⟩)
    exact (hon w hj).trans (trdeg_le_of_injective (IntermediateField.inclusion hincl)
      (IntermediateField.inclusion_injective hincl))
  · exact hoff z (linearIndependent_finCons.mpr ⟨hz, hs⟩) ha hb

end OMA.R_Erdos967_erdos_967_variants_two_three_five_R1_H1_R1
