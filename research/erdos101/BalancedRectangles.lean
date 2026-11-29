import Mathlib

/-!
# Balanced rectangles and conics for Erdős problem 101

For an m by n bipartite gain graph, at least D rectangles in K defect classes
give a factorizable subgraph of size at least D/(mnK). In the other direction,
a factorizable subgraph with M edges gives at least M^4/(m²n²) rectangles of
defect one. The counts are ordered and allow repeated vertices. The file also
identifies factorization with trivial monodromy for the rainbow marked triples.

In coordinates taking a nondegenerate quadrilateral to a projective square,
the first barycentric gains have defect one exactly when the four middle
points and both intersections of opposite carriers lie on one nonzero
(possibly reducible) conic. Marks at the opposite intersections are excluded.
The affine pullback is given explicitly. The finite incidence estimates bound
how often a middle lies on an opposite carrier in a linear family of lines.

The open geometric input is a uniform lower bound on the number of
rectangles in boundedly many defect classes. No such bound is assumed in
the combinatorial or geometric identities proved here.
-/

namespace RectangleExtraction
open Finset

/-- The rectangle with pivot (u,v) and closing edge (x,z) uses only marked
edges. Its gain product divided by the product on the other diagonal is t. -/
def closes {U V G : Type*} [CommGroup G] (E : Finset (U × V)) (g : U → V → G)
    (u : U) (v : V) (t : G) (e : U × V) : Prop :=
  (u,v) ∈ E ∧ (u,e.2) ∈ E ∧ (e.1,v) ∈ E ∧
  g e.1 e.2*g u v = t*g e.1 v*g u e.2

/-- All closing edges at one pivot with a common gain product admit a
factorization. The product can be any group element. -/
theorem pivot_factors {U V G : Type*} [CommGroup G] (E : Finset (U × V)) (g : U → V → G)
    (u : U) (v : V) (t : G) :
    ∃ l : U → G, ∃ r : V → G, ∀ e ∈ E, closes E g u v t e → g e.1 e.2 = l e.1 / r e.2 := by
  refine ⟨fun x ↦ t*g x v, fun z ↦ g u v / g u z,?_⟩
  intro e _ hh
  have h := hh.2.2.2
  calc
    g e.1 e.2 = (g e.1 e.2*g u v)/(g u v) := by simp
    _ = _ := by rw [h]; simp [div_div_eq_mul_div]

/-- Finite averaging over pivots and ratio classes. The factorization holds
on at least the mean number of closing edges. -/
theorem extract {U V G : Type*} [Fintype U] [Fintype V] [CommGroup G]
    (E : Finset (U × V)) (g : U → V → G) (L : Finset G)
    (C : U × V → G → Finset (U × V))
    (correct : ∀ p t, ∀ e ∈ C p t, e ∈ E ∧ closes E g p.1 p.2 t e)
    (total : ℝ) (pos : 0 < total)
    (count : total ≤ ∑ p : U × V, ∑ t ∈ L, ((C p t).card:ℝ)) :
    ∃ A ⊆ E, total ≤ (Fintype.card U:ℝ)*Fintype.card V*L.card*A.card ∧
      ∃ l : U → G, ∃ r : V → G, ∀ e ∈ A, g e.1 e.2=l e.1/r e.2 := by
  classical
  let P := (Finset.univ : Finset (U × V)) ×ˢ L
  have nonempty : P.Nonempty := by
    by_contra! h
    have zero : ∑ p : U × V, ∑ t ∈ L, ((C p t).card:ℝ) = 0 := by
      rw [← Finset.sum_product']
      change (∑ z ∈ P, ((C z.1 z.2).card:ℝ))=0
      rw [h,Finset.sum_empty]
    linarith
  obtain ⟨m,hm,max⟩ := P.exists_max_image (fun z ↦ (C z.1 z.2).card) nonempty
  have incl : C m.1 m.2 ⊆ E := fun e he ↦ (correct _ _ _ he).1
  obtain ⟨l,r,fac⟩ := pivot_factors E g m.1.1 m.1.2 m.2
  refine ⟨C m.1 m.2,incl,?_,l,r,fun e he ↦ fac e (incl he) (correct _ _ _ he).2⟩
  calc
    total ≤ ∑ p : U × V, ∑ t ∈ L, ((C p t).card:ℝ) := count
    _ = ∑ z ∈ P, ((C z.1 z.2).card:ℝ) := (Finset.sum_product' ..).symm
    _ ≤ ∑ _z ∈ P, ((C m.1 m.2).card:ℝ) := Finset.sum_le_sum (fun z hz ↦ by exact_mod_cast max z hz)
    _ = _ := by simp [P,Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,mul_assoc]

/-- A potential on the point set is a conserved value along every path in
the relation from the registered target. -/
theorem paths {X G : Type*} [CommGroup G] (a : X → G)
    (R : X × G → X × G → Prop)
    (step : ∀ p q, R p q → p.2/a p.1=q.2/a q.1)
    {x : X} {i j : G} (path : Relation.EqvGen R (x,i) (x,j)) : i=j := by
  have inv {p q : X × G} (walk : Relation.EqvGen R p q) : p.2/a p.1=q.2/a q.1 := by
    induction walk with
    | rel x y h => exact step x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i j => exact i.trans j
  simpa only [div_left_inj] using inv path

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

namespace RectangleExtraction

/-- A gain relation stable under multiplication in the fiber has trivial
monodromy precisely when it admits a potential on the vertex set. -/
theorem potential_iff {X G : Type*} [CommGroup G] (R : X × G → X × G → Prop)
    (scale : ∀ p q, R p q → ∀ t : G, R (p.1,p.2*t) (q.1,q.2*t)) :
    (∀ x i j, Relation.EqvGen R (x,i) (x,j) → i=j) ↔
      ∃ h : X → G, ∀ p q, R p q → p.2/h p.1=q.2/h q.1 := by
  classical
  constructor
  · intro mono
    let H := Relation.EqvGen R
    have shift {p q : X × G} (w : H p q) (t : G) : H (p.1,p.2*t) (q.1,q.2*t) := by
      induction w with
      | rel x y e => exact .rel _ _ (scale _ _ e t)
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ i j => exact .trans _ _ _ i j
    let s : Setoid X := {
      r := fun x y ↦ ∃ g, H (x,1) (y,g)
      iseqv := {
        refl := fun x ↦ ⟨1,.refl _⟩
        symm := by
          rintro x y ⟨g,w⟩
          refine ⟨g⁻¹,?_⟩
          simpa using shift (.symm _ _ w) g⁻¹
        trans := by
          rintro x y z ⟨a,w⟩ ⟨b,v⟩
          refine ⟨b*a,.trans _ _ _ w ?_⟩
          simpa using shift v a } }
    let comp (x : X) := Quotient.mk s x
    let root (x : X) := (comp x).out
    have reaches (x : X) : ∃ a, H (root x,1) (x,a) :=
      @Quotient.exact X s _ _ (Quotient.out_eq (comp x))
    let h (x : X) := (reaches x).choose
    have walk (x : X) : H (root x,1) (x,h x) := (reaches x).choose_spec
    refine ⟨h,?_⟩
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    have adj : H (x,1) (y,j/i) := by
      simpa [div_eq_mul_inv] using shift (.rel _ _ e) i⁻¹
    have same : root x = root y := congrArg Quotient.out (@Quotient.sound X s x y ⟨j/i,adj⟩)
    have join : H (x,h x) (y,j/i*h x) := by simpa using shift adj (h x)
    have w := Relation.EqvGen.trans _ _ _ (walk x) join
    rw [same] at w
    have eq := mono y _ _ (Relation.EqvGen.trans _ _ _ (.symm _ _ (walk y)) w)
    change i/h x=j/h y
    apply (div_eq_div_iff_mul_eq_mul).mpr
    rw [eq]
    rw [← mul_assoc, mul_comm i, div_mul_cancel]
  · rintro ⟨h,step⟩ x i j w
    exact paths h R step w

end RectangleExtraction

namespace RectangleExtraction

/-- The first coefficient in the registered geometric relation is the gain
on the edge from the last point to the first. -/
def markRel {I X G : Type*} [CommGroup G] (T : Finset I) (f z : I → X) (a : I → G)
    (p q : X × G) : Prop :=
  ∃ e ∈ T, z e=p.1 ∧ f e=q.1 ∧ a e=q.2/p.2

theorem marked_potential {I X G : Type*} [CommGroup G] (T : Finset I)
    (f z : I → X) (a : I → G) :
    (∀ x i j, Relation.EqvGen (markRel T f z a) (x,i) (x,j) → i=j) ↔
    ∃ h : X → G, ∀ e ∈ T, a e=h (f e)/h (z e) := by
  have sc : ∀ p q, markRel T f z a p q → ∀ t, markRel T f z a (p.1,p.2*t) (q.1,q.2*t) := by
    rintro p q ⟨e,he,e1,e2,ea⟩ t
    exact ⟨e,he,e1,e2,by simpa using ea⟩
  rw [potential_iff _ sc]
  constructor
  · rintro ⟨h,step⟩
    refine ⟨h,?_⟩
    intro e he
    have rel : markRel T f z a (z e,1) (f e,a e) :=
      ⟨e,he,rfl,rfl,by simp⟩
    have inv := step _ _ rel
    change 1/h (z e) = a e/h (f e) at inv
    apply eq_div_of_mul_eq'
    simpa [mul_comm] using ((div_eq_div_iff_mul_eq_mul).mp inv).symm
  · rintro ⟨h,fac⟩
    refine ⟨h,?_⟩
    rintro p q ⟨e,he,hz,hf,ha⟩
    rw [← hz,← hf]
    apply div_eq_div_iff_mul_eq_mul.mpr
    have eq := div_eq_div_iff_mul_eq_mul.mp ((fac e he).symm.trans ha)
    simpa [mul_comm] using eq

/-- A disjoint coloring of first and last endpoints lets two independent
bipartite potentials be glued into the one potential used in the path
relation. This specializes directly to the rainbow triples of Erdős 101. -/
theorem colored_paths {I X G : Type*} [CommGroup G] (T : Finset I)
    (f z : I → X) (a : I → G) (c : X → Fin 3)
    (color : ∀ e∈T, c (f e)=0 ∧ c (z e)=2) :
    (∀ x i j, Relation.EqvGen (markRel T f z a) (x,i) (x,j) → i=j) ↔
    ∃ l r : X → G, ∀ e ∈ T, a e=l (f e)/r (z e) := by
  rw [marked_potential]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,h,hh⟩
  · rintro ⟨l,r,hh⟩
    refine ⟨fun x ↦ if c x=0 then l x else r x,?_⟩
    intro e he
    simpa [(color e he).1,(color e he).2] using hh e he

end RectangleExtraction

namespace RectangleExtraction

/-- Homogeneous degree-two interpolation of a value at each corner of the
unit square. These conics pass through both axis points at infinity. -/
def cornerConic (v00 v10 v11 v01 X Y W : ℝ) : ℝ :=
  v00*(W-X)*(W-Y)+v10*X*(W-Y)+v11*X*Y+v01*(W-X)*Y

/-- Projective square coordinates are ordered X0, Z0, X1, Z1 around the
boundary. Their chosen homogeneous lifts have arbitrary nonzero last
coordinates x,z,u,v. Each marked middle point is represented by Zj - aij Xi.
Marks at the intersections of opposite carriers are excluded because they
lie on every conic in the pencil. -/
theorem frame_conic (a b c d x z u v : ℝ)
    (hx : x ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (w0 : z-a*x ≠ 0) (w1 : z-b*u ≠ 0) (w2 : v-d*u ≠ 0) (w3 : v-c*x ≠ 0) :
    a*d=b*c ↔ ∃ P Q R : ℝ,
      cornerConic 1 P Q R z 0 (z-a*x) = 0 ∧
      cornerConic 1 P Q R (z-b*u) (-b*u) (z-b*u) = 0 ∧
      cornerConic 1 P Q R (-d*u) (v-d*u) (v-d*u) = 0 ∧
      cornerConic 1 P Q R 0 v (v-c*x) = 0 := by
  have edge (P Q R : ℝ) :
      cornerConic 1 P Q R z 0 (z-a*x) = (P*z-a*x)*(z-a*x) ∧
      cornerConic 1 P Q R (z-b*u) (-b*u) (z-b*u) = (P*z-Q*b*u)*(z-b*u) ∧
      cornerConic 1 P Q R (-d*u) (v-d*u) (v-d*u) = (R*v-Q*d*u)*(v-d*u) ∧
      cornerConic 1 P Q R 0 v (v-c*x) = (R*v-c*x)*(v-c*x) := by
    unfold cornerConic
    exact ⟨by ring,by ring,by ring,by ring⟩
  constructor
  · intro h
    let P := a*x/z
    let Q := a*x/(b*u)
    let R := c*x/v
    refine ⟨P,Q,R,?_⟩
    obtain ⟨e0,e1,e2,e3⟩ := edge P Q R
    rw [e0,e1,e2,e3]
    unfold P Q R
    constructor
    · field_simp
      ring
    constructor
    · field_simp
      ring
    constructor
    · field_simp
      linear_combination -x*(v-d*u)*h
    · field_simp
      ring
  · rintro ⟨P,Q,R,k0,k1,k2,k3⟩
    obtain ⟨e0,e1,e2,e3⟩ := edge P Q R
    rw [e0] at k0
    rw [e1] at k1
    rw [e2] at k2
    rw [e3] at k3
    have j0 := (mul_eq_zero.mp k0).resolve_right w0
    have j1 := (mul_eq_zero.mp k1).resolve_right w1
    have j2 := (mul_eq_zero.mp k2).resolve_right w2
    have j3 := (mul_eq_zero.mp k3).resolve_right w3
    apply (mul_left_cancel₀ hx)
    linear_combination -d*j0 + d*j1 - b*j2 + b*j3

end RectangleExtraction

namespace RectangleExtraction

def quadratic (l m a b c d X Y W : ℝ) : ℝ :=
  l*X^2+m*Y^2+a*X*Y+b*X*W+c*Y*W+d*W^2

/-- Six-point conic criterion in projective coordinates. No restriction is
placed on the quadratic form except nontriviality and the six incidences. -/
theorem six_on_conic (a b c d x z u v : ℝ)
    (hx : x ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hb : b ≠ 0)
    (w0 : z-a*x ≠ 0) (w1 : z-b*u ≠ 0) (w2 : v-d*u ≠ 0) (w3 : v-c*x ≠ 0) :
    a*d=b*c ↔ ∃ l m A B C D : ℝ,
      (∃ X Y W, quadratic l m A B C D X Y W ≠ 0) ∧
      quadratic l m A B C D 1 0 0=0 ∧ quadratic l m A B C D 0 1 0=0 ∧
      quadratic l m A B C D z 0 (z-a*x)=0 ∧
      quadratic l m A B C D (z-b*u) (-b*u) (z-b*u)=0 ∧
      quadratic l m A B C D (-d*u) (v-d*u) (v-d*u)=0 ∧
      quadratic l m A B C D 0 v (v-c*x)=0 := by
  rw [frame_conic a b c d x z u v hx hz hu hv hb w0 w1 w2 w3]
  constructor
  · rintro ⟨P,Q,R,e0,e1,e2,e3⟩
    have identify (X Y W : ℝ) :
        quadratic 0 0 (Q-P-R+1) (P-1) (R-1) 1 X Y W =
        cornerConic 1 P Q R X Y W := by unfold quadratic cornerConic; ring
    refine ⟨0,0,Q-P-R+1,P-1,R-1,1,⟨0,0,1,by simp [quadratic]⟩,
      by simp [quadratic],by simp [quadratic],?_⟩
    simpa only [identify] using And.intro e0 (And.intro e1 (And.intro e2 e3))
  · rintro ⟨l,m,A,B,C,D,⟨X,Y,W,nz⟩,hl,hm,e0,e1,e2,e3⟩
    simp [quadratic] at hl hm
    subst l
    subst m
    have hd : D ≠ 0 := by
      intro zero
      rw [zero] at e0 e1 e3 nz
      have bb : B=0 := by
        simpa [quadratic,hz,w0] using e0
      have cc : C=0 := by
        simpa [quadratic,hv,w3] using e3
      have aa : A=0 := by
        simpa [quadratic,bb,cc,w1,hb,hu] using e1
      simp [quadratic,aa,bb,cc] at nz
    let P := (D+B)/D
    let Q := (D+B+C+A)/D
    let R := (D+C)/D
    have identify (X Y W : ℝ) : cornerConic 1 P Q R X Y W =
        quadratic 0 0 A B C D X Y W/D := by
      unfold P Q R cornerConic quadratic
      field_simp
      ring
    refine ⟨P,Q,R,?_⟩
    simp only [identify,e0,e1,e2,e3,zero_div,and_self]

end RectangleExtraction

namespace RectangleExtraction

/-- The matrix carrying (0,0), (1,0), (h,k), (0,1), in that order, to the
four corners of the projective unit square. Points are homogeneous triples. -/
def squareMap (h k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (k*(h+k-1)*p.1, h*(h+k-1)*p.2.1, k*(k-1)*p.1+h*(h-1)*p.2.1+h*k*p.2.2)

/-- Pullback of the square conic, normalized to have a nonzero value at
the first corner whenever the quadrilateral is nondegenerate. -/
def planeConic (h k P Q R : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let q := squareMap h k p
  cornerConic 1 P Q R q.1 q.2.1 q.2.2

/-- The two intersections of opposite carriers may be points at infinity.
Every member of the pencil vanishes at both of them. -/
theorem opposite_intersections (h k P Q R : ℝ) :
    planeConic h k P Q R (h,0,1-k)=0 ∧
    planeConic h k P Q R (0,k,1-h)=0 ∧
    planeConic h k P Q R (0,0,1)=(h*k)^2 := by
  unfold planeConic squareMap cornerConic
  dsimp
  exact ⟨by ring,by ring,by ring⟩

/-- In affine coordinates placing three corners at (0,0), (1,0), (0,1),
write the last corner as (h,k). Each of the four homogeneous marks is
Zj - gain * Xi. This criterion applies to every nondegenerate quadrilateral
in these coordinates whose marks miss the intersections of opposite sides. -/
theorem affine_conic (a b c d h k : ℝ)
    (hh : h ≠ 0) (hk : k ≠ 0) (hl : h+k-1 ≠ 0) (hb : b ≠ 0)
    (w0 : k*(h+k-1)-a*(h*k) ≠ 0)
    (w1 : k*(h+k-1)-b*(h*k*(h+k-1)) ≠ 0)
    (w2 : h*(h+k-1)-d*(h*k*(h+k-1)) ≠ 0)
    (w3 : h*(h+k-1)-c*(h*k) ≠ 0) :
    a*d=b*c ↔ ∃ P Q R : ℝ,
      planeConic h k P Q R (1,0,1-a)=0 ∧
      planeConic h k P Q R (1-b*h,-b*k,1-b)=0 ∧
      planeConic h k P Q R (-d*h,1-d*k,1-d)=0 ∧
      planeConic h k P Q R (0,1,1-c)=0 := by
  let x := h*k
  let z := k*(h+k-1)
  let u := h*k*(h+k-1)
  let v := h*(h+k-1)
  have m0 : squareMap h k (1,0,1-a)=(z,0,z-a*x) := by
    unfold squareMap x z
    ext <;> dsimp <;> ring
  have m1 : squareMap h k (1-b*h,-b*k,1-b)=(z-b*u,-b*u,z-b*u) := by
    unfold squareMap z u
    ext <;> dsimp <;> ring
  have m2 : squareMap h k (-d*h,1-d*k,1-d)=(-d*u,v-d*u,v-d*u) := by
    unfold squareMap v u
    ext <;> dsimp <;> ring
  have m3 : squareMap h k (0,1,1-c)=(0,v,v-c*x) := by
    unfold squareMap x v
    ext <;> dsimp <;> ring
  simp only [planeConic,m0,m1,m2,m3]
  exact frame_conic a b c d x z u v (mul_ne_zero hh hk) (mul_ne_zero hk hl)
    (mul_ne_zero (mul_ne_zero hh hk) hl) (mul_ne_zero hh hl) hb w0 w1 w2 w3

end RectangleExtraction

namespace RectangleExtraction
open Finset
open scoped Classical

/-- In a linear family of finite blocks of size at least k+1, the points
other than p in the blocks through p are disjoint. -/
theorem lines_through {V W : Type*} (S : Finset V) {p : V} (hp : p∈S)
    (D : Finset W) (B : W → Finset V) (k : ℕ)
    (sub : ∀ e∈D, B e ⊆ S) (hits : ∀ e∈D, p∈B e)
    (size : ∀ e∈D, k+1 ≤ (B e).card)
    (unique : ∀ e∈D, ∀ f∈D, ∀ q≠p, q∈B e → q∈B f → e=f) :
    k*D.card ≤ S.card-1 := by
  classical
  let F (e : W) := (B e).erase p
  have dis : (D:Set W).PairwiseDisjoint F := by
    intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨qn,qe⟩ := Finset.mem_erase.mp hq
    exact ne (unique e he f hf q qn qe (Finset.mem_erase.mp hq').2)
  have incl : D.biUnion F ⊆ S.erase p := by
    intro q hq
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨qn,qe⟩ := Finset.mem_erase.mp h
    exact Finset.mem_erase.mpr ⟨qn,sub e he qe⟩
  calc
    k*D.card = ∑ _e ∈ D, k := by simp [mul_comm]
    _ ≤ ∑ e ∈ D, (F e).card := by
      apply Finset.sum_le_sum
      intro e he
      rw [show (F e).card = (B e).card-1 from Finset.card_erase_of_mem (hits e he)]
      have := size e he
      omega
    _ = (D.biUnion F).card := (Finset.card_biUnion dis).symm
    _ ≤ (S.erase p).card := Finset.card_le_card incl
    _ = _ := Finset.card_erase_of_mem hp

/-- The ordered opposite-edge pairs in which the source's mark lies on
the other edge's carrier. -/
noncomputable def opposites {U V : Type*} (E : Finset (U × V)) (D : U × V → Finset (U × V)) :
    Finset ((U × V) × (U × V)) :=
  E.biUnion fun e ↦ (D e).image (fun f ↦ (e,f))

theorem opposite_count {U V : Type*} (E : Finset (U × V)) (D : U × V → Finset (U × V))
    (k : ℕ) (bound : ∀ e∈E, (D e).card ≤ k) : (opposites E D).card ≤ E.card*k := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro e he
  exact Finset.card_image_le.trans (bound e he)

/-- Exchange the columns of two diagonally opposite corners. -/
def cross {U V : Type*} : ((U × V) × (U × V)) ≃ ((U × V) × (U × V)) where
  toFun := fun ⟨⟨x,z⟩,⟨u,v⟩⟩ ↦ ((x,v),(u,z))
  invFun := fun ⟨⟨x,z⟩,⟨u,v⟩⟩ ↦ ((x,v),(u,z))
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

/-- All four choices of the edge whose marked middle lies on the opposite
carrier in a rectangle. -/
noncomputable def badCorners {U V : Type*} (D : Finset ((U × V) × (U × V))) :=
  let σ := (Equiv.prodComm (U × V) (U × V)).toEmbedding
  D ∪ D.map σ ∪ D.map cross.toEmbedding ∪ (D.map σ).map cross.toEmbedding

theorem bad_corner_bound {U V : Type*} (D : Finset ((U × V) × (U × V))) :
    (badCorners D).card ≤ 4*D.card := by
  classical
  unfold badCorners
  dsimp only
  calc
    _ ≤ ((D ∪ D.map _ ∪ D.map _).card) + ((D.map _).map _).card := Finset.card_union_le ..
    _ ≤ ((D ∪ D.map _).card + (D.map _).card) + ((D.map _).map _).card := by gcongr; apply Finset.card_union_le
    _ ≤ ((D.card+(D.map _).card)+(D.map _).card)+((D.map _).map _).card := by gcongr; apply Finset.card_union_le
    _ = _ := by simp; omega

end RectangleExtraction

namespace RectangleExtraction

/-- On a square with middle sites (r,0), (1,s), (t,1), (0,u), the first
barycentric gains have equal diagonal products exactly when a conic through
the two axis points at infinity contains the four sites. The conic is allowed
to be reducible. Its value at (0,0) is normalized to one. -/
theorem square_conic (r s t u : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (hs' : s-1 ≠ 0) (ht' : t-1 ≠ 0) :
    (r-1)/r * (t/(t-1)) = s/(s-1) * ((u-1)/u) ↔
      ∃ A B C : ℝ, B*r+1=0 ∧ A*s+B+C*s+1=0 ∧ A*t+B*t+C+1=0 ∧ C*u+1=0 := by
  have equiv : (r-1)/r * (t/(t-1)) = s/(s-1) * ((u-1)/u) ↔
      (r-1)*t*u*(s-1)-r*(t-1)*(u-1)*s=0 := by
    field_simp [hr,hu,ht',hs']
    constructor <;> intro h <;> linear_combination h
  rw [equiv]
  constructor
  · intro h
    refine ⟨(u+r*s-r*u)/(r*s*u),-1/r,-1/u,?_,?_,?_,?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      linear_combination h
    · field_simp
      ring
  · rintro ⟨A,B,C,h0,h1,h2,h3⟩
    linear_combination r*u*s*h2 - r*u*t*h1 - u*(s*t-t)*h0 - r*(s-t*s)*h3

/-- Under a projective change of coordinates the gain is rescaled by one
factor at each endpoint. Thus its rectangular defect is invariant. -/
theorem rescaled_defect {G : Type*} [CommGroup G] (a b c d x u z v : G) :
    ((a*x/z)*(d*u/v))/((b*x/v)*(c*u/z)) = (a*d)/(b*c) := by
  have move (a d x u z v : G) : (a*x/z)*(d*u/v)=(a*d)*((x*u)/(z*v)) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl
  rw [move,move,mul_comm v z,mul_div_mul_right_eq_div]

end RectangleExtraction
