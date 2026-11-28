import Mathlib

/-!
# Quadratic factorizations of arithmetic progressions of quartics

If all eighteen shifts P - jT of an integral quartic P with leading coefficient A
split into two quadratics over the rationals, then 32045 divides A*T. A second
divisibility condition uses the linear coefficient of the depressed quartic. An
explicit finite set indexed by the divisors of that coefficient bounds the possible
constants for asymmetric monic quartics.

The quartic construction in the Erdős 396 team notes 231897 and 231927 comes from
https://github.com/Dolcruz/open-math-agents/blob/89c5a1afa6c5681f1b3b8abfec815eba02c3de1b/research/erdos396/Erdos396QuarticCertificate.py .
For that construction, precisely offsets 0 through 3 split among the first eighteen.
These results concern polynomial factorization over the rationals. Existence of
an eighteen-term numerical witness for Erdős 396 remains open.
-/

namespace QuarticShift
open Polynomial

/-- Coefficients of a product of two monic quadratics. -/
def Split {K : Type*} [CommRing K] (B C D E : K) : Prop :=
  ∃ u v w z : K, u+w=B ∧ v+z+u*w=C ∧ u*z+w*v=D ∧ v*z=E

/-- Clear a non-unit leading coefficient by substituting y = Ax. -/
theorem clearLeading {A B C D E u v w z : ℚ}
    (s1 : A*(u+w)=B) (s2 : A*(v+z+u*w)=C) (s3 : A*(u*z+w*v)=D) (s4 : A*(v*z)=E) :
    Split B (A*C) (A^2*D) (A^3*E) := by
  refine ⟨A*u,A^2*v,A*w,A^2*z,?_,?_,?_,?_⟩
  all_goals first | linear_combination s1 | linear_combination A*s2 |
    linear_combination A^2*s3 | linear_combination A^3*s4

noncomputable def quad {K : Type*} [CommRing K] (u v : K) : K[X] := X^2+C u*X+C v

noncomputable def monicQuartic {K : Type*} [CommRing K] (b c d e : K) : K[X] :=
  X^4+C b*X^3+C c*X^2+C d*X+C e

theorem monicQuad {K : Type*} [CommRing K] [Nontrivial K] (u v : K) : (quad u v).Monic := by
  unfold quad
  rw [add_assoc]
  apply monic_X_pow_add
  compute_degree <;> norm_num

theorem monicFour (b c d e : ℤ) : (monicQuartic b c d e).Monic := by
  unfold monicQuartic
  simp only [add_assoc]
  apply monic_X_pow_add
  compute_degree <;> norm_num

theorem product_id {K : Type*} [CommRing K] (u v w z : K) :
    quad u v * quad w z = monicQuartic (u+w) (v+z+u*w) (u*z+w*v) (v*z) := by
  unfold quad monicQuartic
  simp only [map_add,map_mul]
  ring

theorem integralFactor {f : ℤ[X]} (hf : f.Monic) {u v : ℚ}
    (h : quad u v ∣ f.map (algebraMap ℤ ℚ)) :
    ∃ U V : ℤ, (U:ℚ)=u ∧ (V:ℚ)=v := by
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf h
  rw [(monicQuad u v).leadingCoeff,C_1,mul_one] at hg
  have h1 := congrArg (fun a : ℚ[X] ↦ a.coeff 1) hg
  have h0 := congrArg (fun a : ℚ[X] ↦ a.coeff 0) hg
  refine ⟨g.coeff 1,g.coeff 0,?_,?_⟩
  · simpa [quad,coeff_X_pow] using h1
  · simpa [quad] using h0

theorem descend {B C D E : ℤ} (h : Split (B:ℚ) (C:ℚ) (D:ℚ) (E:ℚ)) :
    Split B C D E := by
  obtain ⟨u,v,w,z,b,c,d,e⟩ := h
  have eq : quad u v * quad w z = (monicQuartic B C D E).map (algebraMap ℤ ℚ) := by
    rw [product_id,b,c,d,e]
    simp [monicQuartic]
  have m := monicFour B C D E
  obtain ⟨U,V,hu,hv⟩ := integralFactor m (eq ▸ dvd_mul_right _ _)
  obtain ⟨W,Z,hw,hz⟩ := integralFactor m (eq ▸ dvd_mul_left _ _)
  subst u; subst v; subst w; subst z
  exact ⟨U,V,W,Z,by exact_mod_cast b,by exact_mod_cast c,by exact_mod_cast d,by exact_mod_cast e⟩

theorem mapSplit {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) {b c d e : K}
    (h : Split b c d e) : Split (f b) (f c) (f d) (f e) := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz⟩ := h
  refine ⟨f u,f v,f w,f z,?_,?_,?_,?_⟩
  all_goals simp [← hu,← hv,← hw,← hz]

theorem depress {K : Type*} [CommRing K] {B C D E : K} (s : Split B C D E) :
    Split 0 (16*C-6*B^2) (8*(B^3-4*B*C+8*D)) (-3*B^4+16*B^2*C-64*B*D+256*E) := by
  obtain ⟨u,v,w,z,rfl,rfl,rfl,rfl⟩ := s
  let B := u+w
  refine ⟨4*u-2*B,B^2-4*u*B+16*v,4*w-2*B,B^2-4*w*B+16*z,?_,?_,?_,?_⟩
  all_goals dsimp [B]; ring

theorem symmetric {K : Type*} [Field K] {a c : K} (h : Split 0 a 0 c) :
    IsSquare c ∨ IsSquare (a^2-4*c) := by
  obtain ⟨u,v,w,z,sum,mid,lin,rfl⟩ := h
  have neg : w = -u := by linear_combination sum
  subst w
  have prod : u*(z-v)=0 := by linear_combination lin
  rcases mul_eq_zero.mp prod with uz | vz
  · subst u
    right
    refine ⟨z-v,?_⟩
    rw [← mid]
    ring
  · have eq := sub_eq_zero.mp vz
    subst z
    exact Or.inl ⟨v,rfl⟩

end QuarticShift

namespace QuarticShift

def nonzeroSquares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.erase 0).image (fun u : ZMod p ↦ u^2)

theorem asymmetric_value {K : Type*} [Field K] {a b c : K} (four : (4:K)≠0)
    (nb : b≠0) (h : Split 0 a b c) :
    ∃ x : K, x≠0 ∧ c = (x^2*(a+x^2)^2-b^2)/(4*x^2) := by
  obtain ⟨u,v,w,z,sw,ma,li,rfl⟩ := h
  have eq : w = -u := by linear_combination sw
  subst w
  have hu : u≠0 := by
    rintro rfl
    simp at li
    exact nb li.symm
  refine ⟨u,hu,(eq_div_iff (mul_ne_zero four (pow_ne_zero _ hu))).mpr ?_⟩
  rw [← ma,← li]
  ring

theorem asymmetric_window {p L : ℕ} [Fact p.Prime] {a b c d : ZMod p}
    (four : (4 : ZMod p) ≠ 0) (nb : b≠0) (nd : d≠0) (len : L ≤ p)
    (splits : ∀ j < L, Split 0 a b (c+(j:ZMod p)*d)) :
    L ≤ (nonzeroSquares p).card := by
  let J := Finset.range L
  let f := fun j : ℕ ↦ c+(j:ZMod p)*d
  let g := fun t : ZMod p ↦ (t*(a+t)^2-b^2)/(4*t)
  have inj : Set.InjOn f (J : Set ℕ) := by
    intro i hi j hj eq
    have same : (i:ZMod p) = j := mul_right_cancel₀ nd (add_left_cancel eq)
    have il : i<p := lt_of_lt_of_le (Finset.mem_range.mp hi) len
    have jl : j<p := lt_of_lt_of_le (Finset.mem_range.mp hj) len
    simpa only [ZMod.val_natCast_of_lt il,ZMod.val_natCast_of_lt jl] using congrArg ZMod.val same
  have sub : J.image f ⊆ (nonzeroSquares p).image g := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u,nonzero,s⟩ := asymmetric_value four nb (splits j (Finset.mem_range.mp hj))
    refine Finset.mem_image.mpr ⟨u^2,?_,s.symm⟩
    exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨nonzero,Finset.mem_univ u⟩,rfl⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injOn inj, Finset.card_range] at le

def squareValues (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image (fun x : ZMod p ↦ x*x)

theorem square_mem {p : ℕ} [NeZero p] {x : ZMod p} (h : IsSquare x) : x ∈ squareValues p := by
  obtain ⟨t,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ t,rfl⟩

/-- A square multiplier does not affect the two necessary square tests. -/
theorem scale_square_tests {K : Type*} [Field K] {a x : K} (nz : a ≠ 0) :
    IsSquare x ∨ IsSquare (a^2-4*x) →
      IsSquare (x/a^2) ∨ IsSquare (1-4*(x/a^2)) := by
  rintro (⟨t,ht⟩ | ⟨t,ht⟩)
  · left
    refine ⟨t/a,?_⟩
    rw [ht]
    field_simp
  · right
    refine ⟨t/a,?_⟩
    field_simp [nz]
    linear_combination ht

def Bad (p L : ℕ) [NeZero p] (a c d : ZMod p) : Prop :=
  ∃ j : Fin L, (c+(j.val:ZMod p)*d) ∉ squareValues p ∧
    a^2-4*(c+(j.val:ZMod p)*d) ∉ squareValues p

instance (p L : ℕ) [NeZero p] (a c d : ZMod p) : Decidable (Bad p L a c d) := by
  unfold Bad
  infer_instance

theorem symmetric_window {p L : ℕ} [Fact p.Prime] {a c d : ZMod p} (nd : d≠0)
    (bad : ∀ a0 : Bool, ∀ c0 d0 : ZMod p, d0≠0 → Bad p L (if a0 then 1 else 0) c0 d0)
    (splits : ∀ j < L, Split 0 a 0 (c+(j:ZMod p)*d)) : False := by
  by_cases z : a=0
  · subst a
    obtain ⟨j,one,two⟩ := bad false c d nd
    rcases symmetric (splits _ j.isLt) with x | x
    · exact one (square_mem x)
    · exact two (square_mem x)
  · obtain ⟨j,one,two⟩ := bad true (c/a^2) (d/a^2) (div_ne_zero nd (pow_ne_zero _ z))
    have s := scale_square_tests z (symmetric (splits _ j.isLt))
    have alg : (c+(j.val:ZMod p)*d)/a^2 = c/a^2+(j.val:ZMod p)*(d/a^2) := by ring
    rw [alg] at s
    rcases s with x | x
    · exact one (square_mem x)
    · apply two
      simpa using square_mem x

end QuarticShift

namespace QuarticShift
instance fact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem card5 : (nonzeroSquares 5).card = 2 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem bad5 : ∀ a : Bool, ∀ c d : ZMod 5, d≠0 → Bad 5 5 (if a then 1 else 0) c d := by decide +kernel
theorem no5 {a b c d : ZMod 5} (nd : d≠0) (s : ∀ j : ℕ, j < 5 → Split 0 a b (c+(j:ZMod 5)*d)) : False := by
  by_cases nz : b=0
  · subst b
    exact symmetric_window nd bad5 s
  · have count := asymmetric_window (by decide) nz nd (by decide : 5 ≤ 5) s
    rw [card5] at count
    omega

instance fact13 : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem card13 : (nonzeroSquares 13).card = 6 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem bad13 : ∀ a : Bool, ∀ c d : ZMod 13, d≠0 → Bad 13 13 (if a then 1 else 0) c d := by decide +kernel
theorem no13 {a b c d : ZMod 13} (nd : d≠0) (s : ∀ j : ℕ, j < 13 → Split 0 a b (c+(j:ZMod 13)*d)) : False := by
  by_cases nz : b=0
  · subst b
    exact symmetric_window nd bad13 s
  · have count := asymmetric_window (by decide) nz nd (by decide : 13 ≤ 13) s
    rw [card13] at count
    omega

instance fact17 : Fact (Nat.Prime 17) := ⟨by decide⟩
theorem card17 : (nonzeroSquares 17).card = 8 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem bad17 : ∀ a : Bool, ∀ c d : ZMod 17, d≠0 → Bad 17 17 (if a then 1 else 0) c d := by decide +kernel
theorem no17 {a b c d : ZMod 17} (nd : d≠0) (s : ∀ j : ℕ, j < 17 → Split 0 a b (c+(j:ZMod 17)*d)) : False := by
  by_cases nz : b=0
  · subst b
    exact symmetric_window nd bad17 s
  · have count := asymmetric_window (by decide) nz nd (by decide : 17 ≤ 17) s
    rw [card17] at count
    omega

instance fact29 : Fact (Nat.Prime 29) := ⟨by decide⟩
theorem card29 : (nonzeroSquares 29).card = 14 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem bad29 : ∀ a : Bool, ∀ c d : ZMod 29, d≠0 → Bad 29 18 (if a then 1 else 0) c d := by decide +kernel
theorem no29 {a b c d : ZMod 29} (nd : d≠0) (s : ∀ j : ℕ, j < 18 → Split 0 a b (c+(j:ZMod 29)*d)) : False := by
  by_cases nz : b=0
  · subst b
    exact symmetric_window nd bad29 s
  · have count := asymmetric_window (by decide) nz nd (by decide : 18 ≤ 29) s
    rw [card29] at count
    omega

end QuarticShift

namespace QuarticShift

/-- The rational factorization after dividing a quartic by its leading coefficient. -/
def RationalPairs (A B C D E : ℤ) : Prop :=
  ∃ u v w z : ℚ, (A:ℚ)*(u+w)=B ∧ (A:ℚ)*(v+z+u*w)=C ∧
    (A:ℚ)*(u*z+w*v)=D ∧ (A:ℚ)*(v*z)=E

/-- A quadratic factorization over the rationals produces a depressed
factorization in every residue field, with constant step -256 A^3 T. -/
theorem reduction {p : ℕ} [Fact p.Prime] {A B C D E T : ℤ} {j : ℕ}
    (h : RationalPairs A B C D (E-(j:ℤ)*T)) :
    Split (0:ZMod p)
      (16*(A:ZMod p)*C-6*(B:ZMod p)^2)
      (8*((B:ZMod p)^3-4*(B:ZMod p)*A*C+8*(A:ZMod p)^2*D))
      ((-3*(B:ZMod p)^4+16*(B:ZMod p)^2*A*C-64*(B:ZMod p)*A^2*D+256*(A:ZMod p)^3*E)
        +(j:ZMod p)*(-256*(A:ZMod p)^3*T)) := by
  obtain ⟨u,v,w,z,h1,h2,h3,h4⟩ := h
  have s : Split (B:ℚ) ((A*C:ℤ):ℚ) ((A^2*D:ℤ):ℚ) ((A^3*(E-j*T):ℤ):ℚ) := by
    push_cast
    push_cast at h4
    exact clearLeading h1 h2 h3 h4
  have t := depress (mapSplit (Int.castRingHom (ZMod p)) (descend s))
  simp only [Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at t
  convert t using 1 <;> ring

theorem necessary {p L : ℕ} [Fact p.Prime] {A B C D E T : ℤ}
    (good : (256:ZMod p)≠0)
    (forbid : ∀ {a b c d : ZMod p}, d≠0 → (∀ j < L, Split 0 a b (c+(j:ZMod p)*d)) → False)
    (family : ∀ j < L, RationalPairs A B C D (E-(j:ℤ)*T)) : (p:ℤ) ∣ A*T := by
  by_contra bad
  have nz : ((A*T:ℤ):ZMod p)≠0 := fun eq ↦ bad ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq)
  rw [Int.cast_mul] at nz
  have unit : -256*(A:ZMod p)^3*T ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr good) (pow_ne_zero _ (left_ne_zero_of_mul nz))) (right_ne_zero_of_mul nz)
  exact forbid unit (fun j hj ↦ reduction (family j hj))

theorem five_obstruction {A B C D E T : ℤ}
    (all : ∀ j : ℕ, j < 5 → RationalPairs A B C D (E-(j:ℤ)*T)) : (5:ℤ) ∣ A*T :=
  necessary (by decide : (256:ZMod 5)≠0) (@no5) all

theorem eighteen_obstruction {A B C D E T : ℤ}
    (all : ∀ j : ℕ, j < 18 → RationalPairs A B C D (E-(j:ℤ)*T)) : (32045:ℤ) ∣ A*T := by
  have d5 := five_obstruction (fun j (hj : j < 5) ↦ all j (by omega))
  have d13 := necessary (by decide : (256:ZMod 13)≠0) (@no13) (fun j (hj : j < 13) ↦ all j (by omega))
  have d17 := necessary (by decide : (256:ZMod 17)≠0) (@no17) (fun j (hj : j < 17) ↦ all j (by omega))
  have d29 := necessary (by decide : (256:ZMod 29)≠0) (@no29) all
  have c1 : IsCoprime (5:ℤ) 13 := ⟨8,-3,by norm_num⟩
  have c2 : IsCoprime (5*13:ℤ) 17 := ⟨11,-42,by norm_num⟩
  have c3 : IsCoprime (5*13*17:ℤ) 29 := ⟨10,-381,by norm_num⟩
  exact c3.mul_dvd (c2.mul_dvd (c1.mul_dvd d5 d13) d17) d29

end QuarticShift

namespace QuarticShift

def omissions {p : ℕ} [NeZero p] (B C D E : ZMod p) : Prop :=
  ∀ u v : ZMod p, let w := B-u; let z := C-u*w-v
                  u*z+w*v ≠ D ∨ v*z ≠ E

instance {p : ℕ} [NeZero p] (B C D E : ZMod p) : Decidable (omissions B C D E) := by
  unfold omissions
  infer_instance

theorem no_rational_factors {p : ℕ} [Fact p.Prime] {B C D E : ℤ}
    (test : omissions (B:ZMod p) (C:ZMod p) (D:ZMod p) (E:ZMod p)) :
    ¬ Split (B:ℚ) (C:ℚ) (D:ℚ) (E:ℚ) := by
  intro q
  obtain ⟨u,v,w,z,b,c,d,e⟩ := mapSplit (Int.castRingHom (ZMod p)) (descend q)
  simp only [Int.coe_castRingHom] at b c d e
  have sw : (B:ZMod p)-u = w := by linear_combination -b
  have sz : (C:ZMod p)-u*w-v = z := by linear_combination -c
  have bad := test u v
  dsimp only at bad
  rw [sw,sz] at bad
  exact bad.elim (fun h ↦ h d) (fun h ↦ h e)

/-- The quartic family in Dolcruz's note 231897, before an affine change of parameter. -/
def numeratorFactors (j : ℕ) : Prop :=
  Split (2:ℚ) (1-2*10913267012041) (-2*10913267012041)
    (10913267012041^2-809729^2-3419201986200*(j:ℚ))


private theorem present0 : numeratorFactors 0 :=
  ⟨1,-10913267821770,1,-10913266202312,by norm_num,by norm_num,by norm_num,by norm_num⟩
private theorem present1 : numeratorFactors 1 :=
  ⟨1,-10913269030670,1,-10913264993412,by norm_num,by norm_num,by norm_num,by norm_num⟩
private theorem present2 : numeratorFactors 2 :=
  ⟨1,-10913269749570,1,-10913264274512,by norm_num,by norm_num,by norm_num,by norm_num⟩
private theorem present3 : numeratorFactors 3 :=
  ⟨0,-10913267012041,2,-10913267012040,by norm_num,by norm_num,by norm_num,by norm_num⟩

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 89) := ⟨by decide⟩
set_option maxRecDepth 4000 in
private theorem absent4 : ¬numeratorFactors 4 := by
  have miss := no_rational_factors (p := 31) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876087963569987440)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent5 : ¬numeratorFactors 5 := by
  have miss := no_rational_factors (p := 29) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876084544368001240)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent6 : ¬numeratorFactors 6 := by
  have miss := no_rational_factors (p := 29) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876081125166015040)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent7 : ¬numeratorFactors 7 := by
  have miss := no_rational_factors (p := 19) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876077705964028840)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent8 : ¬numeratorFactors 8 := by
  have miss := no_rational_factors (p := 29) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876074286762042640)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent9 : ¬numeratorFactors 9 := by
  have miss := no_rational_factors (p := 37) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876070867560056440)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent10 : ¬numeratorFactors 10 := by
  have miss := no_rational_factors (p := 19) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876067448358070240)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent11 : ¬numeratorFactors 11 := by
  have miss := no_rational_factors (p := 19) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876064029156084040)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent12 : ¬numeratorFactors 12 := by
  have miss := no_rational_factors (p := 19) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876060609954097840)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent13 : ¬numeratorFactors 13 := by
  have miss := no_rational_factors (p := 37) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876057190752111640)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent14 : ¬numeratorFactors 14 := by
  have miss := no_rational_factors (p := 37) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876053771550125440)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent15 : ¬numeratorFactors 15 := by
  have miss := no_rational_factors (p := 19) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876050352348139240)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent16 : ¬numeratorFactors 16 := by
  have miss := no_rational_factors (p := 89) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876046933146153040)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

set_option maxRecDepth 4000 in
private theorem absent17 : ¬numeratorFactors 17 := by
  have miss := no_rational_factors (p := 29) (B := 2) (C := -21826534024081) (D := -21826534024082) (E := 119099396876043513944166840)
    (by decide +kernel)
  norm_num [numeratorFactors] at miss ⊢
  exact miss

/-- Exactly offsets 0, 1, 2 and 3 in the first eighteen split over the rationals. -/
theorem exact_four {j : ℕ} (bound : j < 18) : numeratorFactors j ↔ j < 4 := by
  interval_cases j
  · simp [present0]
  · simp [present1]
  · simp [present2]
  · simp [present3]
  · simp [absent4]
  · simp [absent5]
  · simp [absent6]
  · simp [absent7]
  · simp [absent8]
  · simp [absent9]
  · simp [absent10]
  · simp [absent11]
  · simp [absent12]
  · simp [absent13]
  · simp [absent14]
  · simp [absent15]
  · simp [absent16]
  · simp [absent17]

end QuarticShift

namespace QuarticShift
open Polynomial

noncomputable def polynomial (A B Cc D E : ℤ) : ℚ[X] :=
  C (A:ℚ)*X^4+C (B:ℚ)*X^3+C (Cc:ℚ)*X^2+C (D:ℚ)*X+C (E:ℚ)

theorem shape_of_quadratic (f : ℚ[X]) (hf : f.natDegree=2) :
    f = C (f.coeff 2)*X^2+C (f.coeff 1)*X+C (f.coeff 0) := by
  calc
    f = ∑ i ∈ Finset.range 3,C (f.coeff i)*X^i := by
      simpa only [C_mul_X_pow_eq_monomial] using f.as_sum_range' 3 (by omega)
    _ = _ := by simp [Finset.sum_range_succ]; ring

theorem pairs_of_product {A B Cc D E : ℤ} {f g : ℚ[X]}
    (hf : f.natDegree=2) (hg : g.natDegree=2)
    (eq : polynomial A B Cc D E = f*g) : RationalPairs A B Cc D E := by
  let a := f.coeff 2
  let b := f.coeff 1
  let c := f.coeff 0
  let d := g.coeff 2
  let e := g.coeff 1
  let k := g.coeff 0
  have az : a≠0 := by
    dsimp [a]
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hf)
  have dz : d≠0 := by
    dsimp [d]
    rw [← hg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hg)
  have prod : polynomial A B Cc D E =
      C (a*d)*X^4+C (a*e+b*d)*X^3+C (a*k+b*e+c*d)*X^2+C (b*k+c*e)*X+C (c*k) := by
    calc
      _ = f*g := eq
      _ = (C a*X^2+C b*X+C c)*(C d*X^2+C e*X+C k) :=
        congrArg₂ (·*·) (shape_of_quadratic f hf) (shape_of_quadratic g hg)
      _ = _ := by simp only [map_add,map_mul]; ring
  have coeffs : (A:ℚ)=a*d ∧ (B:ℚ)=a*e+b*d ∧ (Cc:ℚ)=a*k+b*e+c*d ∧
      (D:ℚ)=b*k+c*e ∧ (E:ℚ)=c*k := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have h := congrArg (fun q : ℚ[X] ↦ q.coeff 4) prod
      simp only [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
      norm_num at h
      exact h
    · have h := congrArg (fun q : ℚ[X] ↦ q.coeff 3) prod
      simp only [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
      norm_num at h
      exact h
    · have h := congrArg (fun q : ℚ[X] ↦ q.coeff 2) prod
      simp only [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
      norm_num at h
      exact h
    · have h := congrArg (fun q : ℚ[X] ↦ q.coeff 1) prod
      simp only [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
      norm_num at h
      exact h
    · have h := congrArg (fun q : ℚ[X] ↦ q.coeff 0) prod
      simp only [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h
      norm_num at h
      exact h
  obtain ⟨hA,hB,hC,hD,hE⟩ := coeffs
  refine ⟨b/a,c/a,e/d,k/d,?_,?_,?_,?_⟩
  all_goals rw [hA]; first | rw [hB] | rw [hC] | rw [hD] | rw [hE]
  all_goals field_simp [az,dz] <;> ring

theorem eighteen_polynomial_shifts {A B C D E T : ℤ}
    (all : ∀ j : ℕ, j < 18 → ∃ f g : ℚ[X], f.natDegree=2 ∧ g.natDegree=2 ∧
      polynomial A B C D (E-(j:ℤ)*T) = f*g) : (32045:ℤ) ∣ A*T := by
  apply eighteen_obstruction
  intro j hj
  obtain ⟨f,g,hf,hg,h⟩ := all j hj
  exact pairs_of_product hf hg h

end QuarticShift

namespace QuarticShift

theorem invariant_prime {p L : ℕ} [Fact p.Prime] {A B C D E T : ℤ}
    (four : (4:ZMod p) ≠ 0) (eight : (8:ZMod p) ≠ 0) (stepUnit : (256:ZMod p) ≠ 0)
    (len : L ≤ p) (count : (nonzeroSquares p).card < L)
    (family : ∀ j : ℕ, j < L → RationalPairs A B C D (E-(j:ℤ)*T)) :
    (p:ℤ) ∣ A*T*(B^3-4*B*A*C+8*A^2*D) := by
  by_contra bad
  have nz : ((A*T*(B^3-4*B*A*C+8*A^2*D) : ℤ):ZMod p)≠0 :=
    fun h ↦ bad ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  push_cast at nz
  have leading := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have stride := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have lin := mul_ne_zero eight (right_ne_zero_of_mul nz)
  have d : -256*(A:ZMod p)^3*T ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr stepUnit) (pow_ne_zero _ leading)) stride
  exact (not_lt_of_ge (asymmetric_window four lin d len (fun j hj ↦ reduction (family j hj)))) count

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

theorem invariant_product {A B C D E T : ℤ}
    (all : ∀ j : ℕ, j < 18 → RationalPairs A B C D (E-(j:ℤ)*T)) :
    (100280245065:ℤ) ∣ A*T*(B^3-4*B*A*C+8*A^2*D) := by
  have h3 := invariant_prime (p := 3) (L := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 3) ↦ all j (by omega))
  have s3 := h3
  have h5 := invariant_prime (p := 5) (L := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 5) ↦ all j (by omega))
  have c5 : IsCoprime (3:ℤ) 5 := ⟨2,-1,by norm_num⟩
  have s15 : (15:ℤ) ∣ _ := c5.mul_dvd s3 h5
  have h7 := invariant_prime (p := 7) (L := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 7) ↦ all j (by omega))
  have c7 : IsCoprime (15:ℤ) 7 := ⟨1,-2,by norm_num⟩
  have s105 : (105:ℤ) ∣ _ := c7.mul_dvd s15 h7
  have h11 := invariant_prime (p := 11) (L := 11) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 11) ↦ all j (by omega))
  have c11 : IsCoprime (105:ℤ) 11 := ⟨2,-19,by norm_num⟩
  have s1155 : (1155:ℤ) ∣ _ := c11.mul_dvd s105 h11
  have h13 := invariant_prime (p := 13) (L := 13) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 13) ↦ all j (by omega))
  have c13 : IsCoprime (1155:ℤ) 13 := ⟨6,-533,by norm_num⟩
  have s15015 : (15015:ℤ) ∣ _ := c13.mul_dvd s1155 h13
  have h17 := invariant_prime (p := 17) (L := 17) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 17) ↦ all j (by omega))
  have c17 : IsCoprime (15015:ℤ) 17 := ⟨13,-11482,by norm_num⟩
  have s255255 : (255255:ℤ) ∣ _ := c17.mul_dvd s15015 h17
  have h19 := invariant_prime (p := 19) (L := 18) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 18) ↦ all j (by omega))
  have c19 : IsCoprime (255255:ℤ) 19 := ⟨17,-228386,by norm_num⟩
  have s4849845 : (4849845:ℤ) ∣ _ := c19.mul_dvd s255255 h19
  have h23 := invariant_prime (p := 23) (L := 18) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 18) ↦ all j (by omega))
  have c23 : IsCoprime (4849845:ℤ) 23 := ⟨17,-3584668,by norm_num⟩
  have s111546435 : (111546435:ℤ) ∣ _ := c23.mul_dvd s4849845 h23
  have h29 := invariant_prime (p := 29) (L := 18) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 18) ↦ all j (by omega))
  have c29 : IsCoprime (111546435:ℤ) 29 := ⟨24,-92314291,by norm_num⟩
  have s3234846615 : (3234846615:ℤ) ∣ _ := c29.mul_dvd s111546435 h29
  have h31 := invariant_prime (p := 31) (L := 18) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun j (hj : j < 18) ↦ all j (by omega))
  have c31 : IsCoprime (3234846615:ℤ) 31 := ⟨5,-521749454,by norm_num⟩
  have s100280245065 : (100280245065:ℤ) ∣ _ := c31.mul_dvd s3234846615 h31
  exact s100280245065

end QuarticShift

namespace QuarticShift

/-- The linear coefficient of the translated quartic, up to normalization. -/
def invariant (B C D : ℤ) := B^3-4*B*C+8*D

/-- Reconstruct the constant from the absolute difference of the linear
coefficients of two monic quadratic factors. -/
def constantFromGap (B C I : ℤ) (k : ℕ) : ℤ :=
  let s := (k:ℤ)^2
  (s*(4*C-B^2+s)^2-(I-B*s)^2)/(64*s)

def candidateConstants (B C D : ℤ) : Finset ℤ :=
  (invariant B C D).natAbs.divisors.image (constantFromGap B C (invariant B C D))

theorem mem_candidates {B C D E : ℤ} (hn : invariant B C D ≠ 0)
    (h : Split (B:ℚ) (C:ℚ) (D:ℚ) (E:ℚ)) : E ∈ candidateConstants B C D := by
  obtain ⟨u,v,w,z,rfl,rfl,rfl,rfl⟩ := descend h
  let B := u+w
  let C := v+z+u*w
  let I := invariant B C (u*z+w*v)
  let g := u-w
  have hi : I = g*(B*g+4*(z-v)) := by dsimp [I,invariant,B,C,g]; ring
  have gn : g ≠ 0 := by
    intro zero
    apply hn
    change I = 0
    rw [hi,zero,zero_mul]
  have absSq : (g.natAbs:ℤ)^2 = g^2 := by rw [Int.natCast_natAbs,sq_abs]
  have num : g^2*(4*C-B^2+g^2)^2-(I-B*g^2)^2 = (64*g^2)*(v*z) := by
    dsimp [g,I,B,C,invariant]
    ring
  change v*z ∈ I.natAbs.divisors.image (constantFromGap B C I)
  apply Finset.mem_image.mpr
  refine ⟨g.natAbs,Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_,hi⟩,Int.natAbs_ne_zero.mpr hn⟩,?_⟩
  dsimp only [constantFromGap]
  rw [absSq,num,Int.mul_ediv_cancel_left _ (mul_ne_zero (by norm_num) (pow_ne_zero _ gn))]

theorem card_split_constants {B C D : ℤ} (hn : invariant B C D ≠ 0)
    (S : Finset ℤ) (hs : ∀ E ∈ S, Split (B:ℚ) (C:ℚ) (D:ℚ) (E:ℚ)) :
    S.card ≤ (invariant B C D).natAbs.divisors.card :=
  (Finset.card_le_card fun E he ↦ mem_candidates hn (hs E he)).trans Finset.card_image_le

end QuarticShift
