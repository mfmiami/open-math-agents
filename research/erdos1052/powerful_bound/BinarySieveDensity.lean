import ThinBinaryWindows
import FermatLayerCertificates
import CoupledDensity

/-! Upper bounds uniform in both starting exponents for powerful parts of the form 2^a 5^b. -/
namespace BinarySieveDensity
open Finset Filter Topology PrimeCoordinates JointBands CoupledTable UniformExponentWindows

def binary (S N : ℕ) :=
  ((range N).filter (fun i ↦ OddExponentDensity.allowed (S+i)=true) ∪
   (range N).filter (fun i ↦ ThinBinaryWindows.eligible (S+i))) ∪
   (range N).filter (fun i ↦ 8192∣S+i)

def fiveBand := bandFor five evenLevels

theorem covered (X Y W H : ℕ) : CoupledDensity.realized X Y W H ⊆
    binary X W ×ˢ axis fiveBand Y H := by
  classical
  rintro ⟨i,j⟩ mem
  obtain ⟨bounds,n,h,same⟩ := mem_filter.mp mem
  obtain ⟨il,jl⟩ := mem_product.mp bounds
  change core n=2^(X+i)*5^(Y+j) at same
  apply mem_product.mpr
  constructor
  · rcases FermatLayerCertificates.trichotomy h same with odd|layer|div
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨il,OddExponentDensity.necessary h same (Or.inl rfl) odd⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨il,ThinBinaryWindows.necessary h same layer⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨il,div⟩)
  · by_cases ev : (Y+j)%2=0
    · have pass := SieveProfiles.profiles_sound h same (z:=5) (Or.inr rfl) five (s:=1) (x:=Y+j) (by decide) (by simp) five_ok
      have select : evenLevels (layer 8 (Y+j))=true := by
        simp only [layer,if_pos ev,evenLevels,decide_eq_true_eq]; omega
      exact mem_union_right _ (mem_filter.mpr ⟨jl,bandFor_accepts five evenLevels pass select⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨jl,OddExponentDensity.necessary h same (Or.inr rfl) (Nat.odd_iff.mpr (by omega))⟩)

theorem multiple_blocks (d : ℕ) (dp : 0<d) (k : ℕ) :
    Nat.count (fun i ↦ d∣i) (k*d)=k*1 := by
  have single : (range d).filter (fun i ↦ d∣i)={0} := by
    ext i
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨small,div⟩
      by_contra nz
      exact (Nat.not_le_of_gt small) (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div)
    · rintro rfl; exact ⟨dp,dvd_zero _⟩
  have one : Nat.count (fun i ↦ d∣i) d=1 := by rw [Nat.count_eq_card_filter_range,single,card_singleton]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.count_add,ih,Nat.succ_mul]
    simpa only [Nat.dvd_add_right (dvd_mul_left d k)] using congrArg (k*1+·) one

theorem binary_uniform {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N in atTop, ∀ S, ((binary S N).card:ℝ)/N ≤ 1/8192+ε := by
  have part : (0:ℝ)<ε/3 := by linarith
  have van := tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)
  filter_upwards [odd_uniform part,ThinBinaryWindows.uniform part,van.eventually_lt_const part,
    eventually_ge_atTop 1] with N odd thin tail np S
  have raw := interval_proportion (fun i ↦ 8192∣i) 8192 1 (by decide) (multiple_blocks 8192 (by decide)) S N np
  have cap : (binary S N).card ≤ oddCount S N+ThinBinaryWindows.count S N+Nat.count (fun i ↦ 8192∣S+i) N := by
    rw [oddCount,ThinBinaryWindows.count,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have le := div_le_div_of_nonneg_right
    (show ((binary S N).card:ℝ)≤(oddCount S N:ℝ)+(ThinBinaryWindows.count S N:ℝ)+(Nat.count (fun i ↦ 8192∣S+i) N:ℝ) by exact_mod_cast cap)
    (Nat.cast_nonneg (α:=ℝ) N)
  rw [add_div,add_div] at le
  change 2/(N:ℝ)<ε/3 at tail
  norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one] at raw
  linarith [odd S,thin S]

private theorem five_aligned : SieveProfiles.aligned fiveBand.rows period=true := by decide +kernel

noncomputable def coefficient : ℝ := (1/8192)*share fiveBand period

/-- Combine a binary-exponent cover with the existing band for the exponent of five. -/
theorem uniform_of_cover (U : ℕ → ℕ → Finset ℕ) {v c : ℝ} (non : 0≤v)
    (cover : ∀ X Y W H, CoupledDensity.realized X Y W H ⊆ U X W ×ˢ axis fiveBand Y H)
    (density : ∀ {ε : ℝ}, 0<ε → ∀ᶠ N in atTop, ∀ S, ((U S N).card:ℝ)/N ≤ v+ε)
    (hc : v*share fiveBand period<c) :
    ∃ K : ℕ, ∀ X Y W H : ℕ, K≤W → K≤H → CoupledDensity.proportion X Y W H<c := by
  let inflate (e : ℝ) := (v+e)*(share fiveBand period+e)
  have cont : Continuous inflate := by unfold inflate; fun_prop
  have lim := (cont.continuousAt (x:=0)).tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have zero : inflate 0<c := by simpa [inflate] using hc
  obtain ⟨m,small,mp⟩ := ((lim.eventually_lt_const zero).and (eventually_ge_atTop 1)).exists
  let e : ℝ := 1/(m:ℝ)
  have ep : 0<e := by dsimp [e]; positivity
  obtain ⟨K,large⟩ := eventually_atTop.mp ((density ep).and (axis_uniform fiveBand (by decide : 0<period) five_aligned ep))
  refine ⟨K,?_⟩
  intro X Y W H wp hp
  have a := (large W wp).1 X
  have b := (large H hp).2 Y
  have cap := card_le_card (cover X Y W H)
  rw [card_product] at cap
  unfold CoupledDensity.proportion
  calc
    _ ≤ (((U X W).card:ℝ)*(axis fiveBand Y H).card)/((W:ℝ)*H) :=
      div_le_div_of_nonneg_right (by exact_mod_cast cap) (by positivity)
    _ ≤ inflate e := by
      rw [←div_mul_div_comm]
      exact mul_le_mul a b (by positivity) (by positivity)
    _ < _ := small

theorem uniform_upper {c : ℝ} (hc : coefficient<c) :
    ∃ K : ℕ, ∀ X Y W H : ℕ, K≤W → K≤H → CoupledDensity.proportion X Y W H<c :=
  uniform_of_cover binary (by norm_num : (0:ℝ)≤1/8192) covered binary_uniform hc

theorem five_count : mass fiveBand period=65307671238467916588482852610608293938110584987228442017145730482781369630788287147605024741024357886705167965153807251541202853276035925148617151447764508364339330255813638725383332798994020519241621734544257748735041249563835565596493660694936967921351668877999526165733227740377819140152601250549643648302471682981353866294884117687862688364358254737966692775286396626138630365 := by decide +kernel

theorem coefficient_lt : coefficient<1492706/100000000000 := by
  rw [coefficient,share,five_count,CoupledTable.period]
  norm_num

end BinarySieveDensity
#print axioms BinarySieveDensity.covered
#print axioms BinarySieveDensity.binary_uniform
#print axioms BinarySieveDensity.uniform_upper
#print axioms BinarySieveDensity.coefficient_lt

#print axioms BinarySieveDensity.uniform_of_cover
