import CoupledTable
import UniformExponentWindows

/-! Uniform upper density of realized powerful parts in translated exponent rectangles. -/

namespace CoupledDensity
open Finset Filter Topology PrimeCoordinates SieveProfiles JointBands CoupledTable
open UniformExponentWindows (share)

noncomputable def realized (X Y W H : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range W ×ˢ range H).filter (fun ij ↦ ∃ n, Erdos1052.IsUnitaryPerfect n ∧
    core n=2^(X+ij.1)*5^(Y+ij.2))

noncomputable def proportion (X Y W H : ℕ) : ℝ :=
  ((realized X Y W H).card:ℝ)/((W:ℝ)*H)

def box (A B : Band) (X Y W H : ℕ) :=
  UniformExponentWindows.axis A X W ×ˢ UniformExponentWindows.axis B Y H

private theorem layers (x : ℕ) : (layer 8 x=1 ↔ x%4=2) ∧ (layer 8 x=6 ↔ x%128=64) := by
  simp only [layer]
  split_ifs <;> (try simp_all only [Nat.div_div_eq_div_mul]) <;> (try norm_num at *) <;> try omega

private theorem mem_band {n a b e S i N : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : e=a ∨ e=b) (eq : e=S+i) (lt : i<N)
    (rows : List Row) (pick : ℕ → Bool) (pass : passes rows e=true)
    (hit : e%2=0 → pick (layer rows.length e)=true) :
    i∈UniformExponentWindows.axis (bandFor rows pick) S N := by
  by_cases ev : e%2=0
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,eq ▸ bandFor_accepts rows pick pass (hit ev)⟩)
  · have odd := OddExponentDensity.necessary h same side (Nat.odd_iff.mpr (by omega))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,eq ▸ odd⟩)

private theorem evenLayer {e : ℕ} (ev : e%2=0) : evenLevels (layer 8 e)=true := by
  simp only [layer,if_pos ev,evenLevels,decide_eq_true_eq]; omega

theorem covered (X Y W H : ℕ) : realized X Y W H ⊆
    (box aBase bOther X Y W H ∪ box aTwo bTwo X Y W H) ∪ box aSixtyFour bSixtyFour X Y W H := by
  classical
  rintro ⟨i,j⟩ mem
  obtain ⟨bounds,n,h,same⟩ := mem_filter.mp mem
  obtain ⟨il,jl⟩ := mem_product.mp bounds
  let a := X+i
  let b := Y+j
  change core n=2^a*5^b at same
  have pa := profiles_sound h same (z:=2) (Or.inl rfl) two (s:=1) (x:=a) (by decide) (by simp) two_ok
  have pb := profiles_sound h same (z:=5) (Or.inr rfl) five (s:=1) (x:=b) (by decide) (by simp) five_ok
  have ma := mem_band h same (e:=a) (Or.inl rfl) (S:=X) (i:=i) rfl (mem_range.mp il)
  have mb := mem_band h same (e:=b) (Or.inr rfl) (S:=Y) (i:=j) rfl (mem_range.mp jl)
  by_cases c2 : layer 8 b=1
  · apply mem_union_left; apply mem_union_right; apply mem_product.mpr
    have p := CoupledRows.conditional_pass h same (f:=2) (by decide) ((layers b).1.mp c2) _ cross2_ok two pa
    exact ⟨ma _ _ p (fun ev ↦ evenLayer ev),mb _ _ pb (fun _ ↦ beq_iff_eq.mpr c2)⟩
  by_cases c64 : layer 8 b=6
  · apply mem_union_right; apply mem_product.mpr
    have p := CoupledRows.conditional_pass h same (f:=64) (by decide) ((layers b).2.mp c64) _ cross64_ok two pa
    exact ⟨ma _ _ p (fun ev ↦ evenLayer ev),mb _ _ pb (fun _ ↦ beq_iff_eq.mpr c64)⟩
  · apply mem_union_left; apply mem_union_left; apply mem_product.mpr
    refine ⟨ma _ _ pa (fun ev ↦ evenLayer ev),mb _ _ pb (fun ev ↦ ?_)⟩
    apply decide_eq_true
    exact ⟨of_decide_eq_true (evenLayer ev),c2,c64⟩

/-- Both individual filters allow the seed pair (1042,2). Their factors force 7 twice. -/
theorem example_passes : passes two 1042=true ∧ passes five 2=true := by decide +kernel

theorem example_excluded {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (aa : a%2084=1042) (bb : b%4=2) : False :=
  MixedObstructions.collision_excludes h same (d:=1042) (f:=2) (by decide) (by decide)
    aa bb [13,7,16673,7] (by decide +kernel)

noncomputable def inflated (e : ℝ) : ℝ :=
  (share aBase period+e)*(share bOther period+e) +
  (share aTwo period+e)*(share bTwo period+e) +
  (share aSixtyFour period+e)*(share bSixtyFour period+e)

noncomputable def coefficient := inflated 0

private theorem margin {c : ℝ} (hc : coefficient<c) : ∃ e>0, inflated e<c := by
  have cont : Continuous inflated := by unfold inflated; fun_prop
  have lim := (cont.continuousAt (x:=0)).tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  obtain ⟨k,ok,pos⟩ := ((lim.eventually_lt_const hc).and (eventually_ge_atTop 1)).exists
  exact ⟨1/(k:ℝ),by positivity,ok⟩

private theorem rectangle_bound (A B : Band) (X Y W H : ℕ) {e : ℝ} (ep : 0<e)
    (a : ((UniformExponentWindows.axis A X W).card:ℝ)/W ≤ share A period+e)
    (b : ((UniformExponentWindows.axis B Y H).card:ℝ)/H ≤ share B period+e) :
    ((box A B X Y W H).card:ℝ)/((W:ℝ)*H) ≤ (share A period+e)*(share B period+e) := by
  rw [box,card_product,Nat.cast_mul,←div_mul_div_comm]
  apply mul_le_mul a b (by positivity)
  unfold share
  positivity

/-- The starting exponents are arbitrary, and the two side lengths may grow independently. -/
theorem uniform_upper {c : ℝ} (hc : coefficient<c) :
    ∃ K : ℕ, ∀ X Y W H : ℕ, K≤W → K≤H → proportion X Y W H<c := by
  obtain ⟨e,ep,small⟩ := margin hc
  have pp : 0<period := by decide +kernel
  have all := (((((UniformExponentWindows.axis_uniform aBase pp aBase_aligned ep).and
    (UniformExponentWindows.axis_uniform bOther pp bOther_aligned ep)).and
    (UniformExponentWindows.axis_uniform aTwo pp aTwo_aligned ep)).and
    (UniformExponentWindows.axis_uniform bTwo pp bTwo_aligned ep)).and
    (UniformExponentWindows.axis_uniform aSixtyFour pp aSixtyFour_aligned ep)).and
    (UniformExponentWindows.axis_uniform bSixtyFour pp bSixtyFour_aligned ep)
  obtain ⟨K,hK⟩ := eventually_atTop.mp all
  refine ⟨K,?_⟩
  intro X Y W H wp hp
  obtain ⟨⟨⟨⟨⟨a0,_⟩,a2⟩,_⟩,a64⟩,_⟩ := hK W wp
  obtain ⟨⟨⟨⟨⟨_,b0⟩,_⟩,b2⟩,_⟩,b64⟩ := hK H hp
  have lo := rectangle_bound aBase bOther X Y W H ep (a0 X) (b0 Y)
  have mid := rectangle_bound aTwo bTwo X Y W H ep (a2 X) (b2 Y)
  have hi := rectangle_bound aSixtyFour bSixtyFour X Y W H ep (a64 X) (b64 Y)
  let B0 := box aBase bOther X Y W H
  let B2 := box aTwo bTwo X Y W H
  let B64 := box aSixtyFour bSixtyFour X Y W H
  have cap : (realized X Y W H).card ≤ B0.card+B2.card+B64.card :=
    (card_le_card (covered X Y W H)).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have cap' : ((realized X Y W H).card:ℝ) ≤ (B0.card:ℝ)+(B2.card:ℝ)+(B64.card:ℝ) := by exact_mod_cast cap
  apply lt_of_le_of_lt _ small
  unfold proportion inflated
  have le := div_le_div_of_nonneg_right cap' (show 0≤(W:ℝ)*H by positivity)
  rw [add_div,add_div] at le
  exact le.trans (add_le_add (add_le_add lo mid) hi)

theorem coefficient_lt : coefficient < 930329058/100000000000 := by
  rw [coefficient,inflated]
  simp only [share,add_zero]
  rw [aBase_count,bOther_count,aTwo_count,bTwo_count,aSixtyFour_count,bSixtyFour_count,CoupledTable.period]
  norm_num

/-- More than 99.069670942% are excluded throughout sufficiently wide and tall rectangles. -/
theorem numerical_bound :
    ∃ K : ℕ, ∀ X Y W H : ℕ, K≤W → K≤H → proportion X Y W H<930329058/100000000000 := by
  exact uniform_upper coefficient_lt

end CoupledDensity
#print axioms CoupledDensity.example_excluded
#print axioms CoupledDensity.covered
#print axioms CoupledDensity.uniform_upper
#print axioms CoupledDensity.numerical_bound
