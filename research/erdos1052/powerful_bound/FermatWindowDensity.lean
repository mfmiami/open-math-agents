import HigherFermatLayers
import BinarySieveDensity
import MissingPowerfulParts

/-! An interval-uniform cover by two individual residue classes, multiples of 2^33, and two sets of upper Banach density zero. -/
namespace FermatWindowDensity
open Finset Filter Topology PrimeCoordinates JointBands CoupledTable UniformExponentWindows

def progression (d S N : ℕ) := (range N).filter (fun i ↦ d∣S+i)

def axis (S N : ℕ) :=
  ((((range N).filter (fun i ↦ OddExponentDensity.allowed (S+i)=true) ∪
     (range N).filter (fun i ↦ ThinBinaryWindows.eligible (S+i))) ∪
     progression 2097152 (S+1048576) N) ∪ progression 33554432 (S+16777216) N) ∪
     progression 8589934592 S N

private theorem cover (X Y W H : ℕ) : CoupledDensity.realized X Y W H ⊆
    axis X W ×ˢ UniformExponentWindows.axis BinarySieveDensity.fiveBand Y H := by
  classical
  rintro ⟨i,j⟩ mem
  obtain ⟨_,bm⟩ := mem_product.mp (BinarySieveDensity.covered X Y W H mem)
  obtain ⟨bounds,n,h,same⟩ := mem_filter.mp mem
  have li := (mem_product.mp bounds).1
  change core n=2^(X+i)*5^(Y+j) at same
  refine mem_product.mpr ⟨?_,bm⟩
  rcases HigherFermatLayers.possibilities h same with odd|thin|m20|m24|div
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨li,OddExponentDensity.necessary h same (Or.inl rfl) odd⟩))))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨li,ThinBinaryWindows.necessary h same thin⟩))))
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨li,by dsimp; omega⟩)))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨li,by dsimp; omega⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨li,div⟩)

noncomputable def shareA : ℝ := 1/2097152+1/33554432+1/8589934592

theorem uniform {ε : ℝ} (ep : 0<ε) : ∀ᶠ N in atTop, ∀ S, ((axis S N).card:ℝ)/N ≤ shareA+ε := by
  have part : (0:ℝ)<ε/5 := by linarith
  have van := tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)
  filter_upwards [odd_uniform part,ThinBinaryWindows.uniform part,van.eventually_lt_const part,
    eventually_ge_atTop 1] with N odd thin tail np S
  have prog (d s : ℕ) (pos : 0<d) : ((progression d s N).card:ℝ)/N ≤ 1/(d:ℝ)+2/N := by
    have raw := interval_proportion (fun i ↦ d∣i) d 1 pos (BinarySieveDensity.multiple_blocks d pos) s N np
    simpa only [progression,←Nat.count_eq_card_filter_range,Nat.cast_one,mul_one] using raw
  let A := progression 2097152 (S+1048576) N
  let B := progression 33554432 (S+16777216) N
  let C := progression 8589934592 S N
  have cap : (axis S N).card ≤ oddCount S N+ThinBinaryWindows.count S N+A.card+B.card+C.card := by
    rw [oddCount,ThinBinaryWindows.count,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  have le := div_le_div_of_nonneg_right
    (show ((axis S N).card:ℝ)≤(oddCount S N:ℝ)+(ThinBinaryWindows.count S N:ℝ)+(A.card:ℝ)+(B.card:ℝ)+(C.card:ℝ) by exact_mod_cast cap)
    (Nat.cast_nonneg (α:=ℝ) N)
  simp only [add_div] at le
  have a := prog 2097152 (S+1048576) (by decide)
  have b := prog 33554432 (S+16777216) (by decide)
  have c := prog 8589934592 S (by decide)
  change (A.card:ℝ)/N ≤ 1/2097152+2/N at a
  change (B.card:ℝ)/N ≤ 1/33554432+2/N at b
  change (C.card:ℝ)/N ≤ 1/8589934592+2/N at c
  change 2/(N:ℝ)<ε/5 at tail
  unfold shareA
  linarith [odd S,thin S]

noncomputable def coefficient := shareA*share BinarySieveDensity.fiveBand period

theorem rectangles {c : ℝ} (hc : coefficient<c) :
    ∃ K : ℕ, ∀ X Y W H : ℕ, K≤W → K≤H → CoupledDensity.proportion X Y W H<c :=
  BinarySieveDensity.uniform_of_cover axis (by unfold shareA; positivity) cover uniform hc

theorem magnitudes {c : ℝ} (hc : coefficient<c) : ∀ᶠ T in atTop, PowerfulPartDensity.proportion T<c := by
  obtain ⟨v,lo,hi⟩ := exists_between hc
  have non : 0≤coefficient := by unfold coefficient shareA share; positivity
  exact PowerfulPartDensity.upper_of_windows (non.trans_lt lo) hi (rectangles lo)

theorem coefficient_lt : coefficient < 6196735/100000000000000 := by
  rw [coefficient,shareA,share,BinarySieveDensity.five_count,period]; norm_num

theorem exclusion : ∀ᶠ T : ℕ in atTop, (99999993803265/100000000000000:ℝ) <
    ((PowerfulPartDensity.missing T).card:ℝ)/(PowerfulPartDensity.powerfulValues T).card := by
  have bound := PowerfulPartDensity.exclusion_of_upper (magnitudes coefficient_lt)
  norm_num at bound ⊢
  exact bound

end FermatWindowDensity
#print axioms FermatWindowDensity.rectangles
#print axioms FermatWindowDensity.magnitudes
#print axioms FermatWindowDensity.exclusion
