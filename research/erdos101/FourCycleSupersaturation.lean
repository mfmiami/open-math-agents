import Mathlib

/-!
# Explicit supersaturation of bipartite four-cycles with distinct vertices

If two vertex classes have n elements and at least μ n² edges, there are at
least (μ⁴/2)n⁴ ordered four-cycles with distinct vertices in each class for
n ≥ max(1,4/μ⁴). The count removes at most 2n completions per pivot edge from
the usual four-cycle count obtained by applying Cauchy–Schwarz twice.

This proves the first hypothesis of the rectangle collision reduction for
Erdős problem 101 (pull request 51469).
-/

namespace RectangleExtraction
open Finset

/-- The rectangle with pivot (u,v) and closing edge (x,z) uses only marked
edges. Its gain product divided by the product on the other diagonal is t. -/
def closes {U V G : Type*} [CommGroup G] (E : Finset (U × V)) (g : U → V → G)
    (u : U) (v : V) (t : G) (e : U × V) : Prop :=
  (u,v) ∈ E ∧ (u,e.2) ∈ E ∧ (e.1,v) ∈ E ∧
  g e.1 e.2*g u v = t*g e.1 v*g u e.2


end RectangleExtraction

namespace RectangleExtraction

open Finset

/-- The weighted bipartite four-cycle inequality, including repeated vertices. -/
theorem boxes {U V : Type*} [Fintype U] [Fintype V] (w : U → V → ℝ) :
    (∑ x, ∑ z, w x z)^4 ≤ (Fintype.card U:ℝ)^2*(Fintype.card V:ℝ)^2*
      ∑ p : U × U, (∑ z, w p.1 z*w p.2 z)^2 := by
  classical
  let deg := fun z : V ↦ ∑ x, w x z
  let d := fun p : U × U ↦ ∑ z, w p.1 z * w p.2 z
  have first : (∑ x, ∑ z, w x z)^2 ≤ (Fintype.card V:ℝ)*∑ z, (deg z)^2 := by
    rw [Finset.sum_comm]
    simpa [deg] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=deg))
  have paths : ∑ z, (deg z)^2 = ∑ p, d p := by
    unfold d deg
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have second : (∑ p, d p)^2 ≤ (Fintype.card U:ℝ)^2*∑ p, (d p)^2 := by
    simpa [Fintype.card_prod,Nat.cast_mul,sq] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=d))
  rw [paths] at first
  calc
    _ = ((∑ x, ∑ z, w x z)^2)^2 := by ring
    _ ≤ ((Fintype.card V:ℝ)*∑ p, d p)^2 := by
      exact pow_le_pow_left₀ (sq_nonneg _) first 2
    _ = (Fintype.card V:ℝ)^2 * (∑ p, d p)^2 := mul_pow .. 
    _ ≤ (Fintype.card V:ℝ)^2*((Fintype.card U:ℝ)^2*∑ p, (d p)^2) :=
      mul_le_mul_of_nonneg_left second (sq_nonneg _)
    _ = _ := by unfold d; ring

/-- A factored gain has product one around every four-cycle in its support. -/
theorem factored_box {U V G : Type*} [CommGroup G] (l : U → G) (r : V → G)
    (x u : U) (z v : V) :
    (l x/r z)*(l u/r v)=(l x/r v)*(l u/r z) := by
  simp only [div_eq_mul_inv]
  ac_rfl

end RectangleExtraction

namespace RectangleExtraction
open Finset
open scoped Classical

theorem box_expand {U V : Type*} [Fintype U] [Fintype V] (w : U → V → ℝ) :
    (∑ p : U × U, (∑ z, w p.1 z*w p.2 z)^2) =
    ∑ p : U × V, ∑ e : U × V, w p.1 p.2*w e.1 p.2*(w p.1 e.2*w e.1 e.2) := by
  classical
  simp_rw [Fintype.sum_prod_type,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- The boxes in A are counted as boxes of defect one in E. No regularity or
chord condition on the ambient graph is needed. -/
theorem balanced_count {U V G : Type*} [Fintype U] [Fintype V] [CommGroup G]
    (E A : Finset (U × V)) (g : U → V → G) (sub : A ⊆ E)
    (l : U → G) (r : V → G) (factor : ∀ e ∈ A, g e.1 e.2=l e.1/r e.2) :
    (A.card:ℝ)^4 ≤ (Fintype.card U:ℝ)^2*(Fintype.card V:ℝ)^2*
      ∑ p : U × V, ((E.filter (closes E g p.1 p.2 1)).card:ℝ) := by
  classical
  let w (x : U) (z : V) : ℝ := if (x,z)∈A then 1 else 0
  have mass : (∑ x, ∑ z, w x z) = (A.card:ℝ) := by
    rw [← Fintype.sum_prod_type (f:=fun p : U × V ↦ w p.1 p.2)]
    simp [w]
  have count := boxes w
  rw [mass,box_expand] at count
  apply count.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro p _
  let B := E.filter (closes E g p.1 p.2 1)
  change _ ≤ (B.card:ℝ)
  have card : (B.card:ℝ) = ∑ e : U × V, if e∈B then (1:ℝ) else 0 := by
    simp
  rw [card]
  apply Finset.sum_le_sum
  intro e _
  by_cases h1 : (p.1,p.2)∈A
  · by_cases h2 : (e.1,p.2)∈A
    · by_cases h3 : (p.1,e.2)∈A
      · by_cases h4 : (e.1,e.2)∈A
        · have eq := factored_box l r e.1 p.1 e.2 p.2
          have ok : e∈B := by
            refine Finset.mem_filter.mpr ⟨sub h4,sub h1,sub h3,sub h2,?_⟩
            rw [one_mul,factor (e.1,e.2) h4,factor (p.1,p.2) h1,
              factor (e.1,p.2) h2,factor (p.1,e.2) h3]
            exact eq
          simp [w,h1,h2,h3,h4,ok]
        · simp only [w,if_neg h4,mul_zero]; positivity
      · simp only [w,if_neg h3,zero_mul,mul_zero]; positivity
    · simp only [w,if_neg h2,mul_zero,zero_mul]; positivity
  · simp only [w,if_neg h1,zero_mul]; positivity

end RectangleExtraction


namespace RectangleReduction
open Finset
open scoped Classical

theorem row_count {X Y : Type*} (U : Finset X) (V : Finset Y) (P : X → Y → Prop)
    [∀ x, DecidablePred (P x)] [DecidablePred (fun p : X × Y ↦ P p.1 p.2)] :
    ((U ×ˢ V).filter (fun p ↦ P p.1 p.2)).card =
      ∑ x ∈ U, (V.filter (P x)).card := by
  classical
  calc
    _ = ∑ p ∈ U ×ˢ V, if P p.1 p.2 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ U, ∑ y ∈ V, if P x y then 1 else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : P x y <;> simp [h]
    _ = _ := by simp_rw [← Finset.sum_filter]; simp

end RectangleReduction

namespace FourCycle
open Finset RectangleExtraction
open scoped Classical

/-- The unconstrained four-cycle count as a sum over ordered pivot edges. -/
theorem raw_bound {X : Type*} [Fintype X] (E : Finset (X × X)) :
    (E.card:ℝ)^4 ≤ (Fintype.card X:ℝ)^4*
      ∑ p ∈ E, ((E.filter (fun e ↦ (p.1,e.2)∈E ∧ (e.1,p.2)∈E)).card:ℝ) := by
  classical
  let g := fun (_ _ : X) ↦ (1:ℝˣ)
  have base := balanced_count E E g (by rfl) (fun _ ↦ 1) (fun _ ↦ 1) (by simp [g])
  have identity : (Fintype.card X:ℝ)^2*(Fintype.card X:ℝ)^2=(Fintype.card X:ℝ)^4 := by ring
  rw [identity] at base
  apply base.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let f (p : X × X) := ((E.filter (closes E g p.1 p.2 1)).card:ℝ)
  have restricted : (∑ p, f p)=∑ p∈E,f p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro p _ no
    simp [f,closes,no]
  change (∑ p, f p) ≤ _
  rw [restricted]
  apply Finset.sum_le_sum
  intro p hp
  unfold f
  have incl : E.filter (closes E g p.1 p.2 1) ⊆
      E.filter (fun e ↦ (p.1,e.2)∈E ∧ (e.1,p.2)∈E) := by
    intro e he
    obtain ⟨edge,h⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨edge,h.2.1,h.2.2.1⟩
  exact_mod_cast Finset.card_le_card incl

/-- At a fixed pivot, at most 2n of its rectangles repeat a row or a column. -/
theorem delete_repeats {X : Type*} [Fintype X] (E : Finset (X × X)) (p : X × X) :
    (E.filter (fun e ↦ (p.1,e.2)∈E ∧ (e.1,p.2)∈E)).card ≤
    (E.filter (fun e ↦ p.1 ≠ e.1 ∧ p.2 ≠ e.2 ∧ (p.1,e.2)∈E ∧ (e.1,p.2)∈E)).card +
      2*Fintype.card X := by
  classical
  let A := E.filter (fun e ↦ (p.1,e.2)∈E ∧ (e.1,p.2)∈E)
  let B := E.filter (fun e ↦ p.1 ≠ e.1 ∧ p.2 ≠ e.2 ∧ (p.1,e.2)∈E ∧ (e.1,p.2)∈E)
  let R := E.filter (fun e ↦ p.1=e.1)
  let C := E.filter (fun e ↦ p.2=e.2)
  have sub : A ⊆ B∪R∪C := by
    intro e he
    obtain ⟨h,m⟩ := Finset.mem_filter.mp he
    by_cases r : p.1=e.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,r⟩))
    by_cases c : p.2=e.2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,c⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,r,c,m⟩))
  have row : R.card ≤ Fintype.card X := by
    apply Finset.card_le_card_of_injOn (t:=Finset.univ) Prod.snd (by simp [Set.MapsTo])
    intro e he f hf h
    exact Prod.ext ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2) h
  have col : C.card ≤ Fintype.card X := by
    apply Finset.card_le_card_of_injOn (t:=Finset.univ) Prod.fst (by simp [Set.MapsTo])
    intro e he f hf h
    exact Prod.ext h ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)
  change A.card ≤ B.card+2*Fintype.card X
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (B∪R) C
  have h3 := Finset.card_union_le B R
  omega

/-- The density of nondegenerate rectangles is at least half the fourth
power of the edge density once n ≥ 4/μ⁴. -/
theorem positive_boxes (μ : ℝ) (hμ : 0<μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ E : Finset (X × X),
    μ*(Fintype.card X : ℝ)^2 ≤ E.card →
    κ*(Fintype.card X : ℝ)^4 ≤ (((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge (4/μ^4)
  refine ⟨μ^4/2,by positivity,max 1 N,?_⟩
  intro X _ nlarge E dense
  let n : ℝ := Fintype.card X
  let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
  let small := fun p e : X × X ↦ p.1 ≠ e.1 ∧ p.2 ≠ e.2 ∧ (p.1,e.2)∈E ∧ (e.1,p.2)∈E
  let wide := fun p e : X × X ↦ (p.1,e.2)∈E ∧ (e.1,p.2)∈E
  have posn : 0<n := by
    dsimp [n]
    exact_mod_cast (show 0<Fintype.card X by omega)
  have den : (4:ℝ) ≤ n*μ^4 := by
    apply (div_le_iff₀ (pow_pos hμ 4)).mp
    dsimp only [n]
    exact hN.trans (by exact_mod_cast (show N≤Fintype.card X by omega))
  have count : (∑ p∈E, ((E.filter (small p)).card:ℝ)) = B.card := by
    have h := RectangleReduction.row_count E E small
    exact_mod_cast h.symm
  have raw := raw_bound E
  have joined : (∑ p∈E, ((E.filter (wide p)).card:ℝ)) ≤ (B.card:ℝ)+E.card*(2*n) := by
    calc
      _ ≤ ∑ p∈E, (((E.filter (small p)).card:ℝ)+2*n) := by
        apply Finset.sum_le_sum
        intro p _
        dsimp only [n,small,wide]
        exact_mod_cast delete_repeats E p
      _ = _ := by rw [Finset.sum_add_distrib,count]; simp [nsmul_eq_mul]
  have density : μ^4*n^4 ≤ ∑ p∈E, ((E.filter (wide p)).card:ℝ) := by
    apply (mul_le_mul_iff_right₀ (pow_pos posn 4)).mp
    calc
      n^4*(μ^4*n^4) = (μ*n^2)^4 := by ring
      _ ≤ (E.card:ℝ)^4 := pow_le_pow_left₀ (by positivity) dense 4
      _ ≤ _ := raw
  have edgecap : (E.card:ℝ) ≤ n^2 := by
    dsimp only [n]
    exact_mod_cast (by simpa [Fintype.card_prod,sq] using Finset.card_le_univ E :
      E.card ≤ (Fintype.card X)^2)
  have err : (E.card:ℝ)*(2*n) ≤ μ^4*n^4/2 := by
    calc
      _ ≤ n^2*(2*n) := mul_le_mul_of_nonneg_right edgecap (by positivity)
      _ = 4*(n^3/2) := by ring
      _ ≤ (n*μ^4)*(n^3/2) := mul_le_mul_of_nonneg_right den (by positivity)
      _ = _ := by ring
  change μ^4/2*n^4 ≤ (B.card:ℝ)
  linarith only [density.trans joined,err,show μ^4/2*n^4=μ^4*n^4/2 by ring]

end FourCycle
