import OddExponentDensity
import SieveTable

/-!
# Asymptotic upper density of realized exponent pairs

Odd exponents form a set of density zero. The even exponents must pass
their own finite sieve. We count pairs in [0,N)², with an arbitrary N.
-/

namespace ExponentDensity
open Finset Filter Topology PrimeCoordinates SieveProfiles SieveTable

def blockedRow : Row := [(1,[])]
def evenRows (rs : List Row) : List Row := blockedRow::rs.tail
def axis (rs : List Row) (N : ℕ) :=
  (range N).filter (fun i ↦ OddExponentDensity.allowed i=true) ∪ window rs N 0

noncomputable def realized (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range N ×ˢ range N).filter (fun w ↦
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧ core n=2^w.1*5^w.2)

private theorem axis_mem {l N : ℕ} (r : Row) (rs : List Row) (lt : l < N)
    (pass : passes (r::rs) l=true) (thin : Odd l → OddExponentDensity.allowed l=true) :
    l∈axis (evenRows (r::rs)) N := by
  by_cases ev : l%2=0
  · apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_range.mpr lt,?_⟩
    simpa only [evenRows,List.tail_cons,zero_mul,zero_add,passes,if_pos ev] using pass
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,thin (Nat.odd_iff.mpr (by omega))⟩)

private theorem possible_axis {n a b N : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (ha : a < N) (hb : b < N) :
    a∈axis (evenRows two) N ∧ b∈axis (evenRows five) N := by
  have pa := profiles_sound h same (z:=2) (Or.inl rfl) two (s:=1) (x:=a) (by decide) (by simp) two_ok
  have pb := profiles_sound h same (z:=5) (Or.inr rfl) five (s:=1) (x:=b) (by decide) (by simp) five_ok
  exact ⟨axis_mem two.head! two.tail ha pa (OddExponentDensity.necessary h same (Or.inl rfl)),
    axis_mem five.head! five.tail hb pb (OddExponentDensity.necessary h same (Or.inr rfl))⟩

theorem realized_subset (N : ℕ) :
    realized N ⊆ axis (evenRows two) N ×ˢ axis (evenRows five) N := by
  classical
  rintro ⟨a,b⟩ hz
  obtain ⟨box,n,h,same⟩ := mem_filter.mp hz
  obtain ⟨aN,bN⟩ := mem_product.mp box
  exact mem_product.mpr (possible_axis h same (mem_range.mp aN) (mem_range.mp bN))

noncomputable def envelope (L t N : ℕ) : ℝ :=
  (t:ℝ)/L+(t:ℝ)/N+(OddExponentDensity.count N:ℝ)/N

theorem axis_bound {L : ℕ} (rs : List Row) (pos : 0 < L) (ok : aligned rs L=true)
    {N : ℕ} (np : 0 < N) : ((axis rs N).card:ℝ)/N ≤ envelope L (quota rs L) N := by
  have periodic := OddExponentDensity.block_bound _ L (quota rs L) pos
    (fun j ↦ (count_aligned rs L j ok).le) N
  have cap : (axis rs N).card ≤ OddExponentDensity.count N + Nat.count (fun i ↦ passes rs i=true) N := by
    rw [OddExponentDensity.count,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    simpa [axis,window] using (card_union_le
      ((range N).filter (fun i ↦ OddExponentDensity.allowed i=true))
      ((range N).filter (fun i ↦ passes rs i=true)))
  have rr : ((axis rs N).card:ℝ) ≤ (OddExponentDensity.count N:ℝ)+(Nat.count (fun i ↦ passes rs i=true) N:ℝ) := by exact_mod_cast cap
  unfold envelope
  have posN : (0:ℝ) < N := by exact_mod_cast np
  apply (div_le_iff₀ posN).mpr
  rw [add_mul,add_mul,div_mul_cancel₀ _ posN.ne',div_mul_cancel₀ _ posN.ne']
  linarith

theorem envelope_limit (L t : ℕ) :
    Tendsto (envelope L t) atTop (𝓝 ((t:ℝ)/L)) := by
  have h := (tendsto_const_nhds (x:=(t:ℝ)/L) (f:=atTop)).add
    (tendsto_const_div_atTop_nhds_zero_nat (t:ℝ))
  unfold envelope
  simpa only [add_zero] using h.add OddExponentDensity.zero_density

def aCount := quota (evenRows two) period
def bCount := quota (evenRows five) period
noncomputable def densityBound : ℝ := ((aCount:ℝ)/period)*((bCount:ℝ)/period)
noncomputable def proportion (N : ℕ) : ℝ := ((realized N).card:ℝ)/(N:ℝ)^2

private theorem boxes (N : ℕ) (pos : 0 < N) :
    proportion N ≤ envelope period aCount N * envelope period bCount N := by
  have pp : 0 < period := by decide +kernel
  have a := axis_bound (evenRows two) pp (by decide +kernel) pos
  have b := axis_bound (evenRows five) pp (by decide +kernel) pos
  have sub := card_le_card (realized_subset N)
  rw [card_product] at sub
  change _ ≤ envelope period aCount N at a
  change _ ≤ envelope period bCount N at b
  have non : 0≤envelope period aCount N := (by positivity : 0≤((axis (evenRows two) N).card:ℝ)/N).trans a
  refine LE.le.trans ?_ (mul_le_mul a b (by positivity) non)
  rw [proportion,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast sub) (by positivity)

theorem upper_density {c : ℝ} (above : densityBound < c) :
    ∀ᶠ N in atTop, proportion N < c := by
  have tend := (envelope_limit period aCount).mul (envelope_limit period bCount)
  filter_upwards [tend.eventually_lt_const above,eventually_ge_atTop 1] with N hn hp
  exact (boxes N hp).trans_lt hn

private theorem exact_a : aCount = 12434622413116418468045574347776530330325105104707933503950339876331634073517850287538738853671267352610133750580341920205093133714915926850677764908995835698024727812859274601751950875176887935270549986950805 := by decide +kernel
private theorem exact_b : bCount = 13800217231002632179660990520146723555237071498606186470327109562232194860739145837936695538911906295840172713330531230497541714343722137815805280842631360208095827856944630628448533294325726078274404975912325 := by decide +kernel

/-- Eventually fewer than 1.49926375 percent of pairs can occur. -/
theorem numerical_bound : ∀ᶠ N in atTop, proportion N < 149926375/10000000000 := by
  apply upper_density
  rw [densityBound,exact_a,exact_b,SieveTable.period]
  norm_num

/-- Both examples pass the old coordinate filters despite being impossible. -/
theorem passed_examples : passes two 529=true ∧ passes five 841=true := by decide +kernel

theorem excluded_examples {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) : a≠529 ∧ b≠841 := by
  constructor
  · rintro rfl
    have bad := SieveParity.odd_divisors h same (e:=529) (d:=23) (Or.inl rfl)
      (by decide +kernel) (by decide +kernel)
    exact (by decide : 23%6≠1) bad
  · rintro rfl
    have bad := SieveParity.odd_divisors h same (e:=841) (d:=29) (Or.inr rfl)
      (by decide +kernel) (by decide +kernel)
    exact (by decide : 29%6≠1) bad

end ExponentDensity
#print axioms ExponentDensity.upper_density
#print axioms ExponentDensity.numerical_bound
#print axioms ExponentDensity.excluded_examples
