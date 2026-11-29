import JointBands

/-! Boundary errors for intervals are independent of the left endpoint.
The odd-exponent sieve has upper Banach density zero. -/

namespace UniformExponentWindows
open Finset Filter Topology JointBands

theorem interval_blocks (P : ℕ → Prop) [DecidablePred P] (m t : ℕ) (mp : 0 < m)
    (complete : ∀ k, Nat.count P (k*m)=k*t) (S N : ℕ) :
    Nat.count (fun i ↦ P (S+i)) N ≤ (N/m+2)*t := by
  have lo := Nat.count_monotone P (Nat.div_mul_le_self S m)
  have grow : S+N ≤ ((S+N)/m+1)*m := by
    have d := Nat.div_add_mod' (S+N) m
    have r := Nat.mod_lt (S+N) mp
    rw [Nat.succ_mul]; omega
  have hi := Nat.count_monotone P grow
  rw [complete] at lo
  rw [complete,Nat.count_add] at hi
  have bounds := Nat.add_div_le_div_add_div_add_one S N m
  have prod := Nat.mul_le_mul_right t (show (S+N)/m+1≤S/m+(N/m+2) by omega)
  rw [Nat.add_mul (S/m) (N/m+2) t] at prod
  omega

theorem interval_proportion (P : ℕ → Prop) [DecidablePred P] (m t : ℕ) (mp : 0 < m)
    (complete : ∀ k, Nat.count P (k*m)=k*t) (S N : ℕ) (np : 0<N) :
    (Nat.count (fun i ↦ P (S+i)) N:ℝ)/N ≤ (t:ℝ)/m + (2*t:ℝ)/N := by
  have bound := interval_blocks P m t mp complete S N
  have nn : (0:ℝ)<N := by exact_mod_cast np
  apply (div_le_iff₀ nn).mpr
  calc
    _ ≤ (((N/m+2)*t:ℕ):ℝ) := by exact_mod_cast bound
    _ ≤ ((N:ℝ)/m+2)*t := by push_cast; gcongr; exact Nat.cast_div_le
    _ = _ := by rw [add_mul ((t:ℝ)/m) (2*t/N) (N:ℝ),div_mul_cancel₀ _ nn.ne']; ring

def oddCount (S N : ℕ) := Nat.count (fun i ↦ OddExponentDensity.allowed (S+i)=true) N

theorem odd_uniform {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N in atTop, ∀ S, (oddCount S N:ℝ)/N < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  let m := OddExponentDensity.modulus k
  obtain ⟨pos,_,clean,grow⟩ := OddExponentDensity.modulus_data k
  change 0 < m at pos
  change 3+(k:ℝ)/2 ≤ (m:ℝ)/(m.totient:ℝ) at grow
  have tp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr pos
  have mp : (0:ℝ) < m := by exact_mod_cast pos
  have hk' := (div_lt_iff₀ ep).mp hk
  have g := (le_div_iff₀ tp).mp grow
  have small : (m.totient:ℝ)/m < ε/2 := by
    apply (div_lt_iff₀ mp).mpr
    nlinarith [mul_lt_mul_of_pos_right hk' tp,mul_le_mul_of_nonneg_right g ep.le,mul_pos ep tp]
  have van := tendsto_const_div_atTop_nhds_zero_nat (2*(m.totient:ℝ))
  filter_upwards [van.eventually_lt_const (by linarith : 0<ε/2),eventually_ge_atTop 1] with N tail np S
  have raw := interval_proportion m.Coprime m m.totient pos (OddExponentDensity.coprime_count m) S N np
  have sub : oddCount S N ≤ Nat.count (fun i ↦ m.Coprime (S+i)) N :=
    Nat.count_mono_left (fun i _ hi ↦ OddExponentDensity.coprime clean hi)
  have le := div_le_div_of_nonneg_right (show (oddCount S N:ℝ)≤(Nat.count (fun i ↦ m.Coprime (S+i)) N:ℝ) by exact_mod_cast sub) (Nat.cast_nonneg (α:=ℝ) N)
  change 2*(m.totient:ℝ)/N < ε/2 at tail
  linarith

def axis (s : Band) (S N : ℕ) := (range N).filter (fun i ↦ OddExponentDensity.allowed (S+i)=true) ∪
  (range N).filter (fun i ↦ accepts s.tail s.rows (S+i)=true)

noncomputable def share (s : Band) (L : ℕ) : ℝ := (mass s L:ℝ)/L

theorem axis_uniform (s : Band) {L : ℕ} (pos : 0<L) (ok : SieveProfiles.aligned s.rows L=true)
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N in atTop, ∀ S, ((axis s S N).card:ℝ)/N ≤ share s L+ε := by
  have van := tendsto_const_div_atTop_nhds_zero_nat (2*(mass s L:ℝ))
  have half : (0:ℝ)<ε/2 := by linarith
  filter_upwards [van.eventually_lt_const half,odd_uniform half,eventually_ge_atTop 1] with N tail small np S
  have raw := interval_proportion (fun i ↦ accepts s.tail s.rows i=true) L (mass s L) pos
    (fun k ↦ count_blocks s.tail s.rows L k ok) S N np
  have cap : (axis s S N).card ≤ oddCount S N+Nat.count (fun i ↦ accepts s.tail s.rows (S+i)=true) N := by
    rw [oddCount,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    exact card_union_le _ _
  have le := div_le_div_of_nonneg_right (show ((axis s S N).card:ℝ)≤(oddCount S N:ℝ)+(Nat.count (fun i ↦ accepts s.tail s.rows (S+i)=true) N:ℝ) by exact_mod_cast cap)
    (Nat.cast_nonneg (α:=ℝ) N)
  change 2*(mass s L:ℝ)/N < ε/2 at tail
  rw [add_div] at le
  unfold share
  linarith [small S]

end UniformExponentWindows
#print axioms UniformExponentWindows.odd_uniform
#print axioms UniformExponentWindows.axis_uniform
