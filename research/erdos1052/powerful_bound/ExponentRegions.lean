import CoupledDensity

/-! Count candidates in a finite downward-closed exponent region by covering it
with K-by-K tiles. Shifting an interior tile one place down in each coordinate
puts the whole tile inside the region. -/

namespace ExponentRegions
open Finset CoupledDensity

abbrev Point := ℕ × ℕ
def Downward (s : Finset Point) := ∀ p∈s, ∀ q : Point, q.1≤p.1 → q.2≤p.2 → q∈s
def block (K : ℕ) (p : Point) : Point := (p.1/K,p.2/K)
def digit (K : ℕ) (p : Point) : Point := (p.1%K,p.2%K)
def tiles (s : Finset Point) (K : ℕ) := s.image (block K)
def interiors (s : Finset Point) (K : ℕ) := (tiles s K).filter (fun i ↦ 0 < i.1 ∧ 0 < i.2)

noncomputable def realizedIn (s : Finset Point) := by
  classical
  exact s.filter (fun p ↦ ∃ n, Erdos1052.IsUnitaryPerfect n ∧ PrimeCoordinates.core n=2^p.1*5^p.2)

private theorem boundary (s : Finset Point) (D K : ℕ) (bounded : s ⊆ range D ×ˢ range D) :
    (tiles s K).card ≤ (interiors s K).card+2*D := by
  let edges := ({0}:Finset ℕ) ×ˢ range D ∪ range D ×ˢ ({0}:Finset ℕ)
  have sub : tiles s K ⊆ interiors s K ∪ edges := by
    intro i hi
    by_cases hp : 0 < i.1 ∧ 0 < i.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hp⟩)
    · obtain ⟨p,mem,rfl⟩ := mem_image.mp hi
      obtain ⟨px,py⟩ := mem_product.mp (bounded mem)
      have lx : p.1/K < D := (Nat.div_le_self _ _).trans_lt (mem_range.mp px)
      have ly : p.2/K < D := (Nat.div_le_self _ _).trans_lt (mem_range.mp py)
      apply mem_union_right
      change ¬(0 < p.1/K ∧ 0 < p.2/K) at hp
      by_cases z : p.1/K=0
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr z,mem_range.mpr ly⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_range.mpr lx,mem_singleton.mpr (show p.2/K=0 by
          by_contra neq
          exact hp ⟨Nat.pos_of_ne_zero z,Nat.pos_of_ne_zero neq⟩)⟩)
  have eb : edges.card≤D+D := by simpa [edges] using (card_union_le (({0}:Finset ℕ) ×ˢ range D) (range D ×ˢ ({0}:Finset ℕ)))
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

private theorem prior_lt {j K r : ℕ} (pos : 0 < j) (lt : r < K) : K*(j-1)+r < K*j := by
  have eq : j-1+1=j := by omega
  calc _ < K*(j-1)+K := Nat.add_lt_add_left lt _
       _ = K*j := by rw [←Nat.mul_succ, Nat.succ_eq_add_one,eq]

private theorem inner_area (s : Finset Point) (down : Downward s) {K : ℕ} (kp : 0 < K) :
    (interiors s K).card*(K*K) ≤ s.card := by
  let source := interiors s K ×ˢ (range K ×ˢ range K)
  let fill (v : Point × Point) : Point := (K*(v.1.1-1)+v.2.1,K*(v.1.2-1)+v.2.2)
  have map : Set.MapsTo fill source s := by
    intro v hv
    obtain ⟨intv,rv⟩ := mem_product.mp hv
    obtain ⟨rx,ry⟩ := mem_product.mp rv
    obtain ⟨cell,xpos,ypos⟩ := mem_filter.mp intv
    obtain ⟨p,hp,eq⟩ := mem_image.mp cell
    apply down p hp
    · change K*(v.1.1-1)+v.2.1≤p.1
      have prev := prior_lt xpos (mem_range.mp rx)
      rw [←eq] at prev ⊢
      exact prev.le.trans (by simpa only [block,Nat.mul_comm K] using Nat.div_mul_le_self p.1 K)
    · change K*(v.1.2-1)+v.2.2≤p.2
      have prev := prior_lt ypos (mem_range.mp ry)
      rw [←eq] at prev ⊢
      exact prev.le.trans (by simpa only [block,Nat.mul_comm K] using Nat.div_mul_le_self p.2 K)
  have inj : Set.InjOn fill source := by
    rintro ⟨⟨x,y⟩,⟨a,b⟩⟩ hv ⟨⟨x',y'⟩,⟨a',b'⟩⟩ hw eq
    have info {i r : Point} (h : (i,r)∈source) : 0 < i.1 ∧ 0 < i.2 ∧ r.1 < K ∧ r.2 < K := by
      obtain ⟨t,d⟩ := mem_product.mp h
      exact ⟨(mem_filter.mp t).2.1,(mem_filter.mp t).2.2,mem_range.mp (mem_product.mp d).1,mem_range.mp (mem_product.mp d).2⟩
    obtain ⟨lx,ly,la,lb⟩ := info hv
    obtain ⟨lx',ly',la',lb'⟩ := info hw
    have one {j j' r r' : ℕ} (pj : 0 < j) (pj' : 0 < j') (hr : r < K) (hr' : r'<K)
        (he : K*(j-1)+r=K*(j'-1)+r') : j=j' ∧ r=r' := by
      have quot := congrArg (·/K) he
      have rem := congrArg (·%K) he
      simp only [Nat.mul_add_div kp,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hr',Nat.add_zero] at quot
      simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] at rem
      omega
    obtain ⟨rfl,rfl⟩ := one lx lx' la la' (congrArg Prod.fst eq)
    obtain ⟨rfl,rfl⟩ := one ly ly' lb lb' (congrArg Prod.snd eq)
    rfl
  simpa [source] using card_le_card_of_injOn fill map inj

theorem tile_area (s : Finset Point) (down : Downward s) {D K : ℕ} (bounded : s ⊆ range D ×ˢ range D)
    (kp : 0 < K) : (tiles s K).card*(K*K) ≤ s.card+2*D*(K*K) := by
  have bound := Nat.mul_le_mul_right (K*K) (boundary s D K bounded)
  rw [Nat.add_mul] at bound
  exact bound.trans (Nat.add_le_add_right (inner_area s down kp) _)

private theorem split_count (s : Finset Point) {K : ℕ} (kp : 0 < K) :
    (realizedIn s).card ≤ ∑ i∈tiles s K,(CoupledDensity.realized (K*i.1) (K*i.2) K K).card := by
  classical
  let target := (tiles s K).sigma (fun i ↦ CoupledDensity.realized (K*i.1) (K*i.2) K K)
  let encode (p : Point) : (Σ _ : Point, Point) := ⟨block K p,digit K p⟩
  have maps : Set.MapsTo encode (realizedIn s) target := by
    intro p hp
    obtain ⟨mem,n,h,same⟩ := mem_filter.mp hp
    apply mem_sigma.mpr
    refine ⟨mem_image_of_mem _ mem,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ kp),mem_range.mpr (Nat.mod_lt _ kp)⟩,n,h,?_⟩⟩
    simpa only [encode,block,digit,Nat.div_add_mod] using same
  have inj : Function.Injective encode := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    have first := congrArg (fun t : Σ _ : Point, Point ↦ K*t.1.1+t.2.1) eq
    have last := congrArg (fun t : Σ _ : Point, Point ↦ K*t.1.2+t.2.2) eq
    simp only [encode,block,digit,Nat.div_add_mod] at first last
    exact Prod.ext first last
  simpa only [target,card_sigma] using card_le_card_of_injOn encode maps inj.injOn

/-- A quantitative transfer from square bounds to any downward-closed region. -/
theorem region_bound (s : Finset Point) (down : Downward s) {D K : ℕ}
    (bounded : s ⊆ range D ×ˢ range D) (kp : 0 < K) {c : ℝ} (cp : 0≤c)
    (windows : ∀ X Y, CoupledDensity.proportion X Y K K≤c) :
    ((realizedIn s).card:ℝ) ≤ c*((s.card:ℝ)+2*D*(K:ℝ)^2) := by
  classical
  have le := split_count s kp
  have raw : ((realizedIn s).card:ℝ) ≤ ∑ i∈tiles s K,((CoupledDensity.realized (K*i.1) (K*i.2) K K).card:ℝ) := by exact_mod_cast le
  have cap (i : Point) : ((CoupledDensity.realized (K*i.1) (K*i.2) K K).card:ℝ) ≤ c*((K:ℝ)*K) := by
    have pos : (0:ℝ)<K := by exact_mod_cast kp
    exact (div_le_iff₀ (mul_pos pos pos)).mp (windows _ _)
  have area : ((tiles s K).card:ℝ)*((K:ℝ)*K) ≤ (s.card:ℝ)+2*D*((K:ℝ)*K) := by exact_mod_cast tile_area s down bounded kp
  calc
    _ ≤ ∑ i∈tiles s K,((CoupledDensity.realized (K*i.1) (K*i.2) K K).card:ℝ) := raw
    _ ≤ ∑ _i∈tiles s K,c*((K:ℝ)*K) := sum_le_sum (fun i _ ↦ cap i)
    _ = c*(((tiles s K).card:ℝ)*((K:ℝ)*K)) := by simp; ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left area cp

end ExponentRegions
#print axioms ExponentRegions.region_bound
