import ExponentRegions
import CompletionInverse

/-! Order the candidate powerful parts by their actual integer value. -/

namespace PowerfulPartDensity
open Finset Filter ExponentRegions

def value (p : Point) := 2^p.1*5^p.2
def width (T : ℕ) := Nat.log 2 T+1
def region (T : ℕ) := (range (width T) ×ˢ range (width T)).filter (fun p ↦ value p≤T)

theorem mem_region {p : Point} {T : ℕ} : p∈region T ↔ value p≤T := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h
    have a : 2^p.1≤value p := Nat.le_mul_of_pos_right _ (by positivity)
    have b : 2^p.2≤value p := (Nat.pow_le_pow_left (by decide : 2≤5) p.2).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (a.trans h))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (b.trans h)))⟩,h⟩

theorem downward (T : ℕ) : Downward (region T) := by
  intro p hp q xa yb
  exact mem_region.mpr ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) xa)
    (Nat.pow_le_pow_right (by decide) yb)).trans (mem_region.mp hp))

private theorem area (T : ℕ) (pos : 0 < T) : (width T)^2 ≤ 16*(region T).card := by
  let L := Nat.log 2 T
  let B := L/4+1
  have square : range B ×ˢ range B ⊆ region T := by
    rintro ⟨a,b⟩ mem
    obtain ⟨ax,by'⟩ := mem_product.mp mem
    have al : a < L/4+1 := mem_range.mp ax
    have bl : b < L/4+1 := mem_range.mp by'
    apply mem_region.mpr
    calc
      2^a*5^b ≤ 2^a*(2^3)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(a+3*b) := by rw [pow_add,pow_mul]
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ T := Nat.pow_log_le_self _ pos.ne'
  have inner := card_le_card square
  simp only [card_product,card_range] at inner
  have side : width T≤4*B := by change L+1≤4*(L/4+1); omega
  have ar := Nat.mul_self_le_mul_self side
  calc (width T)^2 ≤ (4*B)*(4*B) := by simpa only [sq] using ar
       _ = 16*(B*B) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ inner

/-- An executable finite set of all unitary perfect numbers whose powerful part is a
product of a power of two and a power of five of value at most T. -/
def numbers (T : ℕ) :=
  (region T).biUnion (fun p ↦ (CompletionInverse.solve (value p)).toFinset)

theorem mem_numbers {n T : ℕ} : n∈numbers T ↔ Erdos1052.IsUnitaryPerfect n ∧
    PrimeCoordinates.core n≤T ∧ ∃ a b : ℕ, PrimeCoordinates.core n=2^a*5^b := by
  constructor
  · intro hn
    obtain ⟨p,hp,sol⟩ := mem_biUnion.mp hn
    have eq : CompletionInverse.solve (value p)=some n := Option.mem_toFinset.mp sol
    obtain ⟨u,same⟩ := (CompletionInverse.solve_iff _ _).mp eq
    exact ⟨u,same ▸ mem_region.mp hp,p.1,p.2,same⟩
  · rintro ⟨u,small,a,b,same⟩
    apply mem_biUnion.mpr
    refine ⟨(a,b),mem_region.mpr (same.ge.trans small),Option.mem_toFinset.mpr ?_⟩
    exact (CompletionInverse.solve_iff _ _).mpr ⟨u,same⟩

private theorem unique_pair : Function.Injective value := by
  intro p q eq
  have coords (s : Point) : (value s).factorization 2=s.1 ∧ (value s).factorization 5=s.2 := by
    rw [value,Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
      (by decide : Nat.Prime 5).factorization_pow]; simp
  have x := coords p
  rw [eq] at x
  exact Prod.ext (x.1.symm.trans (coords q).1) (x.2.symm.trans (coords q).2)

/-- The exponents of a powerful integer are zero or at least two. -/
def candidates (T : ℕ) := (region T).filter (fun p ↦ p.1≠1 ∧ p.2≠1)
def powerfulValues (T : ℕ) := (candidates T).image value

theorem candidate_count (T : ℕ) : (powerfulValues T).card=(candidates T).card :=
  card_image_of_injOn unique_pair.injOn

theorem mem_values {A T : ℕ} : A∈powerfulValues T ↔ A≤T ∧
    ∃ a b : ℕ, a≠1 ∧ b≠1 ∧ 2^a*5^b=A := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨reg,x,y⟩ := mem_filter.mp hp
    exact ⟨mem_region.mp reg,p.1,p.2,x,y,rfl⟩
  · rintro ⟨small,a,b,x,y,rfl⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_region.mpr small,x,y⟩,rfl⟩

private theorem deficit (T : ℕ) : (region T).card≤(candidates T).card+2*width T := by
  let edges := ({1}:Finset ℕ) ×ˢ range (width T) ∪ range (width T) ×ˢ ({1}:Finset ℕ)
  have sub : region T ⊆ candidates T ∪ edges := by
    intro p hp
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
    by_cases px : p.1=1
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr px,y⟩))
    by_cases py : p.2=1
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨x,mem_singleton.mpr py⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,px,py⟩)
  have eb : edges.card≤width T+width T := by
    simpa [edges] using card_union_le (({1}:Finset ℕ) ×ˢ range (width T)) (range (width T) ×ˢ ({1}:Finset ℕ))
  have cap := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem counts_equal (T : ℕ) : (numbers T).card=(realizedIn (region T)).card := by
  classical
  let recover (p : Point) := (CompletionInverse.solve (value p)).getD 0
  have witness {p : Point} (hp : p∈realizedIn (region T)) :
      CompletionInverse.solve (value p)=some (recover p) := by
    obtain ⟨_,n,h,same⟩ := mem_filter.mp hp
    have eq := (CompletionInverse.solve_iff (value p) n).mpr ⟨h,same⟩
    simp [recover,eq]
  have eqsets : numbers T=(realizedIn (region T)).image recover := by
    ext n
    constructor
    · intro hn
      obtain ⟨u,small,a,b,same⟩ := mem_numbers.mp hn
      have eq := (CompletionInverse.solve_iff (value (a,b)) n).mpr ⟨u,same⟩
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_region.mpr (same.ge.trans small),n,u,same⟩,by simp [recover,eq]⟩
    · intro hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,Option.mem_toFinset.mpr (witness hp)⟩
  rw [eqsets]
  apply card_image_of_injOn
  intro p hp q hq same
  have x := ((CompletionInverse.solve_iff _ _).mp (witness hp)).2
  have y := ((CompletionInverse.solve_iff _ _).mp (witness hq)).2
  rw [same] at x
  exact unique_pair (x.symm.trans y)

noncomputable def proportion (T : ℕ) : ℝ := ((numbers T).card:ℝ)/(powerfulValues T).card

/-- Transfer a bound uniform over distant and translated exponent rectangles to the value cutoff. -/
theorem upper_of_windows {c v : ℝ} (vp : 0<v) (gap : v<c)
    (cover : ∃ k : ℕ, ∀ X Y W H : ℕ, k≤W → k≤H → CoupledDensity.proportion X Y W H<v) :
    ∀ᶠ T in atTop, proportion T<c := by
  have gap' : 0<c-v := by linarith
  obtain ⟨k,hk⟩ := cover
  let K := max 1 k
  have kp : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have enough : k≤K := le_max_right _ _
  have windows (X Y : ℕ) : CoupledDensity.proportion X Y K K≤v := (hk X Y K K enough enough).le
  obtain ⟨M,hM⟩ := exists_nat_gt (32*(v*(K:ℝ)^2+c)/(c-v))
  filter_upwards [eventually_ge_atTop (2^M),eventually_ge_atTop 1] with T big pos
  let D := width T
  have dr : (0:ℝ)<D := by exact_mod_cast (Nat.succ_pos (Nat.log 2 T))
  have ar : (D:ℝ)^2≤16*((region T).card:ℝ) := by exact_mod_cast area T pos
  have ap : (0:ℝ)<(candidates T).card := by
    have member : (0,0)∈candidates T := mem_filter.mpr ⟨mem_region.mpr (by simpa [value] using pos),by decide⟩
    exact_mod_cast card_pos.mpr ⟨(0,0),member⟩
  have ml : M≤Nat.log 2 T := Nat.le_log_of_pow_le (by decide) big
  have lt : 32*(v*(K:ℝ)^2+c)/(c-v)<(D:ℝ) := hM.trans_le (by exact_mod_cast (ml.trans (Nat.le_succ _)))
  have small := (div_lt_iff₀ gap').mp lt
  have boundary : v*(2*(D:ℝ)*(K:ℝ)^2)+2*c*D < (c-v)*(region T).card := by
    nlinarith only [mul_lt_mul_of_pos_right small dr,mul_le_mul_of_nonneg_left ar gap'.le]
  have bound := region_bound (region T) (downward T) (D:=D) (filter_subset _ _) kp vp.le windows
  unfold proportion
  rw [counts_equal,candidate_count]
  apply (div_lt_iff₀ ap).mpr
  have cut : ((region T).card:ℝ)≤(candidates T).card+2*(D:ℝ) := by exact_mod_cast deficit T
  nlinarith only [bound,boundary,mul_le_mul_of_nonneg_left cut (vp.trans gap).le]

/-- Fraction of distinct candidate powerful parts up to T that actually occur. -/
theorem upper {c : ℝ} (hc : CoupledDensity.coefficient < c) :
    ∀ᶠ T in atTop, proportion T < c := by
  obtain ⟨v,low,gap⟩ := exists_between hc
  have non : 0≤CoupledDensity.coefficient := by unfold CoupledDensity.coefficient CoupledDensity.inflated UniformExponentWindows.share; positivity
  have vp := non.trans_lt low
  exact upper_of_windows vp gap (CoupledDensity.uniform_upper low)

theorem numerical_bound : ∀ᶠ T in atTop, proportion T < 930329058/100000000000 :=
  upper CoupledDensity.coefficient_lt

end PowerfulPartDensity
#print axioms PowerfulPartDensity.mem_numbers
#print axioms PowerfulPartDensity.counts_equal
#print axioms PowerfulPartDensity.numerical_bound

#print axioms PowerfulPartDensity.upper_of_windows
