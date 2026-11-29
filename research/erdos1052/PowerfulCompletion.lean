import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Powerful parts and the number of unitary perfect integers

The powerful part of a positive integer is the product of its complete
prime powers of exponent at least two. Two unitary perfect numbers with
the same powerful part are equal (core_injective). At most 6 * sqrt X
unitary perfect numbers have powerful part at most X (count_by_core),
where sqrt is the integer square root. In particular the same upper
bound holds for all unitary perfect integers at most X (count_up_to).
The reciprocal s-th powers of their powerful parts and of the numbers
themselves form convergent series for every real s > 1/2.

The prime valuations of (p+1)/p form independent integer columns and
span the prime valuations of every positive rational. For p >= 5 the
greatest prime in a finite relation occurs in just its own column. The
two columns for 2 and 3 have determinant -1. The residual ratio of a
unitary perfect number has coefficients equal to the indicators of its
squarefree part (forced_coefficients).

For the counting bound, write each powerful part as a^2 b^3. In a band
4^j <= b < 4^(j+1), we store the offset b-4^j and a-1 in one integer.
Multiplying twice this integer plus one by 2^j records the band. This
gives an injective encoding at most 6 times the square root of a^2 b^3.

The imported R1 reduction supplies the unitary divisor sum formula of
Subbarao and Warren. The project's R2 reduction already proves uniqueness
of an odd squarefree completion with the dyadic component held fixed.
-/


namespace PrimeCoordinates
open Finset

def val (n q : ℕ) : ℤ := n.factorization q
def col (p q : ℕ) : ℤ := val (p+1) q - val p q

theorem val_prime {p : ℕ} (hp : p.Prime) (q : ℕ) :
    val p q = if p=q then 1 else 0 := by
  simp [val,hp.factorization,Finsupp.single_apply]

theorem diagonal {p : ℕ} (hp : p.Prime) : col p p = -1 := by
  have d : ¬p∣p+1 := by
    intro d
    have := Nat.dvd_sub d (dvd_refl p)
    exact hp.not_dvd_one (by simpa using this)
  simp [col,val,Nat.factorization_eq_zero_of_not_dvd d,hp.factorization_self]

theorem earlier {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (high : 5≤q) (lt : p<q) :
    col p q = 0 := by
  have h₁ := hp.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have strict : p+1<q := by omega
  have no : ¬q∣p+1 := Nat.not_dvd_of_pos_of_lt (by omega) strict
  simp [col,val,Nat.factorization_eq_zero_of_not_dvd no,
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp.pos lt)]

theorem little : col 2 2 = -1 ∧ col 3 2 = 2 ∧ col 2 3 = 1 ∧ col 3 3 = -1 := by
  have four : (4:ℕ).factorization = Finsupp.single 2 2 := by
    simpa only [show (2:ℕ)^2=4 by decide] using (Nat.prime_two.factorization_pow (k:=2))
  norm_num [col,val,show 3+1=4 by decide,show 2+1=3 by decide,four,
    Nat.prime_two.factorization,Nat.prime_three.factorization,Finsupp.single_apply]

/-- Every finite integer relation among the prime columns is trivial. -/
theorem independent {s : Finset ℕ} (primes : ∀ p∈s, Nat.Prime p) (c : ℕ → ℤ)
    (zero : ∀ q, ∑ p∈s, c p * col p q = 0) : ∀ p∈s,c p=0 := by
  classical
  let t := s.filter (fun p ↦ c p≠0)
  have ts : t⊆s := filter_subset _ _
  have ht (q : ℕ) : ∑ p∈t,c p * col p q = 0 := by
    rw [← zero q]
    apply Finset.sum_subset ts
    intro p hp out
    have z : c p=0 := by by_contra nz; exact out (mem_filter.mpr ⟨hp,nz⟩)
    simp [z]
  intro p ps
  by_contra pn
  have pt : p∈t := mem_filter.mpr ⟨ps,pn⟩
  let m := t.max' ⟨p,pt⟩
  have mt : m∈t := max'_mem _ _
  have primeM := primes m (ts mt)
  have cm := (mem_filter.mp mt).2
  by_cases large : 5≤ m
  · have one : ∑ r∈t,c r*col r m = c m*col m m := by
      apply Finset.sum_eq_single_of_mem m mt
      intro r hr ne
      have le : r≤ m := Finset.le_max' t r hr
      simp [earlier (primes r (ts hr)) primeM large (lt_of_le_of_ne le ne)]
    rw [diagonal primeM] at one
    have h := ht m
    omega
  · have sub : t⊆({2,3} : Finset ℕ) := by
      intro r hr
      have le : r≤ m := Finset.le_max' t r hr
      have rp := primes r (ts hr)
      have := rp.two_le
      have := rp.eq_two_or_odd
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    let w (r : ℕ) : ℤ := if r∈t then c r else 0
    have eqn (q : ℕ) : w 2 * col 2 q + w 3 * col 3 q=0 := by
      have ext : ∑ r∈t,w r*col r q = ∑ r∈({2,3}:Finset ℕ),w r*col r q := by
        apply Finset.sum_subset sub
        intro r hr out
        simp [w,out]
      rw [← ht q]
      calc
        _ = ∑ r∈({2,3}:Finset ℕ),w r*col r q := by simp
        _ = _ := ext.symm
        _ = _ := Finset.sum_congr rfl (fun r hr ↦ by simp [w,hr])
    obtain ⟨a,b,d,e⟩ := little
    have at2 := eqn 2
    have at3 := eqn 3
    rw [a,b] at at2
    rw [d,e] at at3
    have z₂ : w 2=0 := by omega
    have z₃ : w 3=0 := by omega
    have cases := sub pt
    simp only [mem_insert,mem_singleton] at cases
    rcases cases with rfl|rfl
    · exact pn (by simpa [w,pt] using z₂)
    · exact pn (by simpa [w,pt] using z₃)

end PrimeCoordinates


namespace PrimeCoordinates
open Finset
open OMA.R_Erdos1052_erdos_1052_R1

def repeated (n : ℕ) := n.primeFactors.filter (fun p ↦ n.factorization p≠1)
def simple (n : ℕ) := n.primeFactors \ repeated n
def core (n : ℕ) := ∏ p∈repeated n, p^n.factorization p
def sigma (n : ℕ) := ∏ p∈n.primeFactors, (1+p^n.factorization p)

theorem repeated_sub (n : ℕ) : repeated n ⊆ n.primeFactors := filter_subset _ _
theorem simple_sub (n : ℕ) : simple n ⊆ n.primeFactors := sdiff_subset

theorem exponent_one {p n : ℕ} (h : p∈simple n) : n.factorization p=1 := by
  obtain ⟨pm,out⟩ := mem_sdiff.mp h
  by_contra ne
  exact out (mem_filter.mpr ⟨pm,ne⟩)

theorem split_base {n : ℕ} (hn : n≠0) : (∏ p∈simple n,p)*core n=n := by
  have step : (∏ p∈simple n,p) = ∏ p∈simple n,p^n.factorization p :=
    Finset.prod_congr rfl (fun p hp ↦ by rw [exponent_one hp,pow_one])
  rw [step]
  exact (Finset.prod_sdiff (repeated_sub n)).trans (prod_primeFactors_pow_self hn)

theorem split_sigma (n : ℕ) : (∏ p∈simple n,(p+1))*sigma (core n)=sigma n := by
  have fac := primeFactors_ppart (repeated_sub n)
  change (core n).primeFactors=repeated n at fac
  have part : sigma (core n) = ∏ p∈repeated n,(1+p^n.factorization p) := by
    rw [sigma,fac]
    apply Finset.prod_congr rfl
    intro p hp
    have f := factorization_ppart (repeated_sub n) p
    change (core n).factorization p=_ at f
    rw [f,if_pos hp]
  rw [part]
  have step : (∏ p∈simple n,(p+1)) = ∏ p∈simple n,(1+p^n.factorization p) :=
    Finset.prod_congr rfl (fun p hp ↦ by rw [exponent_one hp,pow_one,Nat.add_comm])
  rw [step]
  exact Finset.prod_sdiff (repeated_sub n)

theorem val_mul {a b : ℕ} (ha : a≠0) (hb : b≠0) (q : ℕ) :
    val (a*b) q=val a q+val b q := by
  simp [val,Nat.factorization_mul ha hb,Finsupp.add_apply]

theorem val_prod {s : Finset ℕ} {f : ℕ → ℕ} (nz : ∀ p∈s,f p≠0) (q : ℕ) :
    val (∏ p∈s,f p) q = ∑ p∈s,val (f p) q := by
  simp [val,Nat.factorization_prod_apply nz]

/-- The powerful part fixes every valuation of the target squarefree ratio. -/
theorem simple_coordinates {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (q : ℕ) :
    ∑ p∈simple n,col p q = val 2 q + val (core n) q - val (sigma (core n)) q := by
  have base := congrArg (fun x ↦ val x q) (split_base h.2.ne')
  have shift := congrArg (fun x ↦ val x q) (split_sigma n)
  have balance := congrArg (fun x ↦ val x q) (prod_eq_two_mul h)
  change val (sigma n) q=val (2*n) q at balance
  have nz (p : ℕ) (hp : p∈simple n) : p≠0 := (Nat.prime_of_mem_primeFactors (simple_sub n hp)).ne_zero
  have ns (x : ℕ) : sigma x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ by dsimp; omega)
  have nb : core n≠0 := ppart_ne_zero (repeated_sub n)
  rw [val_mul (Finset.prod_ne_zero_iff.mpr nz) nb,val_prod nz] at base
  have pos (p : ℕ) (_ : p∈simple n) : p+1≠0 := by omega
  rw [val_mul (Finset.prod_ne_zero_iff.mpr pos) (ns _),val_prod pos] at shift
  rw [val_mul (by decide) h.2.ne'] at balance
  simp only [col,Finset.sum_sub_distrib]
  omega

theorem indicator_sum {s T : Finset ℕ} (sub : s⊆T) (q : ℕ) :
    ∑ p∈T,(if p∈s then (1:ℤ) else 0)*col p q = ∑ p∈s,col p q := by
  classical
  calc
    _ = ∑ p∈s,(if p∈s then (1:ℤ) else 0)*col p q := by
      symm
      apply Finset.sum_subset sub
      intro p hp out
      simp [out]
    _ = _ := Finset.sum_congr rfl (fun p hp ↦ by simp [hp])

/-- Two unitary perfect numbers with the same powerful part are equal. -/
theorem core_injective {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m) : n=m := by
  classical
  let T := simple n ∪ simple m
  let c (p : ℕ) := (if p∈simple n then (1:ℤ) else 0) - (if p∈simple m then 1 else 0)
  have prime (p : ℕ) (hp : p∈T) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors (simple_sub n h)
    · exact Nat.prime_of_mem_primeFactors (simple_sub m h)
  have zero (q : ℕ) : ∑ p∈T,c p * col p q=0 := by
    simp only [c,sub_mul,Finset.sum_sub_distrib]
    rw [indicator_sum (Finset.subset_union_left (s₂:=simple m)),
      indicator_sum (Finset.subset_union_right (s₁:=simple n))]
    rw [simple_coordinates hn,simple_coordinates hm,same,sub_self]
  have unique := independent prime c zero
  have equal : simple n=simple m := by
    ext p
    by_cases left : p∈simple n <;> by_cases right : p∈simple m
    · simp [left,right]
    · have z := unique p (Finset.mem_union_left _ left)
      simp [c,left,right] at z
    · have z := unique p (Finset.mem_union_right _ right)
      simp [c,left,right] at z
    · simp [left,right]
  calc
    n = _ := (split_base hn.2.ne').symm
    _ = (∏ p∈simple m,p)*core m := by rw [same,equal]
    _ = m := split_base hm.2.ne'

/-- The original finiteness question is equivalent to a uniform bound on powerful parts. -/
theorem finite_iff_bounded_core : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ B : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → core n≤B := by
  let U := {n : ℕ | Erdos1052.IsUnitaryPerfect n}
  constructor
  · intro finite
    obtain ⟨B,cap⟩ := (finite.image core).bddAbove
    exact ⟨B,fun n hn ↦ cap ⟨n,hn,rfl⟩⟩
  · rintro ⟨B,cap⟩
    have bounded : core '' U ⊆ {i : ℕ | i≤B} := by
      rintro _ ⟨n,hn,rfl⟩
      exact cap n hn
    apply ((Set.finite_le_nat B).subset bounded).of_finite_image
    exact fun _ hn _ hm eq ↦ core_injective hn hm eq

end PrimeCoordinates


namespace PrimeCoordinates
open Finset

/-- Integral linear combinations of all prime abundancy columns. -/
def ratioSpan : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (col '' {p : ℕ | p.Prime})

theorem col_mem {p : ℕ} (hp : p.Prime) : col p ∈ ratioSpan :=
  Submodule.subset_span ⟨p,hp,rfl⟩

theorem value_expand (n : ℕ) :
    val n = ∑ p∈n.primeFactors,(n.factorization p : ℤ) • val p := by
  funext q
  simp only [Finset.sum_apply]
  change val n q = ∑ p∈n.primeFactors,(n.factorization p : ℤ) • (val p q)
  simp only [zsmul_eq_mul,Int.cast_id]
  have step : (∑ p∈n.primeFactors,(n.factorization p : ℤ)*val p q) =
      ∑ p∈n.primeFactors, if p=q then (n.factorization p : ℤ) else 0 :=
    Finset.sum_congr rfl (fun p hp ↦ by rw [val_prime (Nat.prime_of_mem_primeFactors hp)]; split_ifs <;> simp)
  rw [step,Finset.sum_ite_eq']
  by_cases present : q∈n.primeFactors
  · simp [present,val]
  · have zero : n.factorization q=0 := by
      simpa [← Nat.support_factorization,Finsupp.mem_support_iff] using present
    simp [present,val,zero]

theorem small_values : val 2 ∈ ratioSpan ∧ val 3 ∈ ratioSpan := by
  have twice : val 4 = val 2+val 2 := by
    funext q
    exact val_mul (a:=2) (b:=2) (by decide) (by decide) q
  have v₂ : val 2 = col 2+col 3 := by
    funext q
    have t := congrFun twice q
    change val 4 q=val 2 q+val 2 q at t
    change val 2 q=(val 3 q-val 2 q)+(val 4 q-val 3 q)
    omega
  have in₂ : val 2 ∈ ratioSpan := by
    rw [v₂]; exact ratioSpan.add_mem (col_mem Nat.prime_two) (col_mem Nat.prime_three)
  refine ⟨?_,?_⟩
  · exact in₂
  · have v₃ : val 3 = col 2+val 2 := by funext q; change _=val 3 q-val 2 q+val 2 q; omega
    rw [v₃]
    exact ratioSpan.add_mem (col_mem Nat.prime_two) in₂

theorem prime_value_mem (p : ℕ) (hp : p.Prime) : val p ∈ ratioSpan := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases two : p=2
    · subst p; exact small_values.1
    by_cases three : p=3
    · subst p; exact small_values.2
    have oddP := hp.eq_two_or_odd.resolve_left two
    have earlierPrime (q : ℕ) (m : q∈(p+1).primeFactors) : q<p := by
      have prime := Nat.prime_of_mem_primeFactors m
      have dv := Nat.dvd_of_mem_primeFactors m
      have le := Nat.le_of_mem_primeFactors m
      have par := prime.eq_two_or_odd
      have neq : q≠p := by
        intro eq
        have dp : p∣p+1 := eq ▸ dv
        have u := Nat.dvd_sub dp (dvd_refl p)
        exact hp.not_dvd_one (by simpa using u)
      have := hp.two_le
      omega
    have plus : val (p+1)∈ratioSpan := by
      rw [value_expand]
      exact Submodule.sum_mem _ (fun q hq ↦ ratioSpan.smul_mem _ (ih q (earlierPrime q hq)
        (Nat.prime_of_mem_primeFactors hq)))
    have eq : val p = val (p+1)-col p := by
      funext q
      change _=val (p+1) q-(val (p+1) q-val p q)
      omega
    rw [eq]
    exact ratioSpan.sub_mem plus (col_mem hp)

/-- Every vector of prime valuations of a positive rational lies in the integral span. -/
theorem rational_value_mem (a b : ℕ) : val a - val b ∈ ratioSpan := by
  have all (n : ℕ) : val n∈ratioSpan := by
    rw [value_expand]
    exact Submodule.sum_mem _ (fun p hp ↦ ratioSpan.smul_mem _ (prime_value_mem p
      (Nat.prime_of_mem_primeFactors hp)))
  exact ratioSpan.sub_mem (all a) (all b)

end PrimeCoordinates


namespace PrimeCoordinates
open Finset

/-- Any finite integer representation of the residual ratio of a unitary
perfect number gives exactly the zero-one indicators of its simple primes. -/
theorem forced_coefficients {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (s : Finset ℕ) (c : ℕ → ℤ) (primes : ∀ p∈s, Nat.Prime p)
    (certificate : ∀ q, ∑ p∈s,c p*col p q = val 2 q+val (core n) q-val (sigma (core n)) q)
    (p : ℕ) :
    (if p∈s then c p else 0) = if p∈simple n then 1 else 0 := by
  classical
  let T := s ∪ simple n
  let w (r : ℕ) : ℤ := (if r∈s then c r else 0) - (if r∈simple n then 1 else 0)
  have primeT (r : ℕ) (hr : r∈T) : Nat.Prime r := by
    rcases Finset.mem_union.mp hr with h|h
    · exact primes r h
    · exact Nat.prime_of_mem_primeFactors (simple_sub n h)
  have expand (q : ℕ) : ∑ r∈T,(if r∈s then c r else 0)*col r q = ∑ r∈s,c r*col r q := by
    calc
      _ = ∑ r∈s,(if r∈s then c r else 0)*col r q := by
        symm
        apply Finset.sum_subset (Finset.subset_union_left (s₂:=simple n))
        intro r hr out
        simp [out]
      _ = _ := Finset.sum_congr rfl (fun r hr ↦ by simp [hr])
  have zero (q : ℕ) : ∑ r∈T,w r*col r q=0 := by
    simp only [w,sub_mul,Finset.sum_sub_distrib]
    rw [expand,indicator_sum (Finset.subset_union_right (s₁:=s)),certificate,simple_coordinates hn,sub_self]
  by_cases mem : p∈T
  · exact sub_eq_zero.mp (independent primeT w zero p mem)
  · have left : p∉s := fun h ↦ mem (Finset.mem_union_left _ h)
    have right : p∉simple n := fun h ↦ mem (Finset.mem_union_right _ h)
    simp [left,right]

end PrimeCoordinates


namespace PrimeCoordinates
open Finset
open OMA.R_Erdos1052_erdos_1052_R1

/-- Write each repeated exponent as twice a nonnegative integer plus three times 0 or 1. -/
def halfExponent (e : ℕ) := (e-3*(e%2))/2
def squareBase (n : ℕ) := ∏ p∈repeated n,p^(halfExponent (n.factorization p))
def cubeBase (n : ℕ) := ∏ p∈repeated n,p^(n.factorization p%2)

theorem exponents_split {e : ℕ} (large : 2≤e) : 2*halfExponent e + 3*(e%2) = e := by
  unfold halfExponent
  omega

theorem split_core (n : ℕ) : (squareBase n)^2*(cubeBase n)^3=core n := by
  rw [squareBase,cubeBase,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pm := repeated_sub n hp
  have pos : n.factorization p≠0 := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization];exact pm)
  have ne := (Finset.mem_filter.mp hp).2
  have eq := exponents_split (e:=n.factorization p) (by omega)
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  omega

theorem bases_positive (n : ℕ) : 0<squareBase n ∧ 0<cubeBase n := by
  constructor <;> apply Finset.prod_pos <;> intro p hp
  all_goals exact pow_pos (Nat.prime_of_mem_primeFactors (repeated_sub n hp)).pos _

def scale (b : ℕ) := 4^(Nat.log 4 b)
def digit (a b : ℕ) := (a-1)*(3*scale b)+(b-scale b)
def encode (a b : ℕ) := 2^(Nat.log 4 b)*(2*digit a b+1)

theorem scale_bounds {b : ℕ} (hb : 0<b) : scale b≤b ∧ b<4*scale b := by
  refine ⟨Nat.pow_log_le_self 4 hb.ne',?_⟩
  have up := Nat.lt_pow_of_log_lt (b:=4) (by decide) (Nat.lt_succ_self (Nat.log 4 b))
  simpa [scale,pow_succ,Nat.mul_comm] using up

theorem recover_exp (j u : ℕ) : (2^j*(2*u+1)).factorization 2=j := by
  have odd : ¬2∣2*u+1 := by omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd odd,Nat.prime_two.factorization_pow]
  simp

theorem encode_injective {a b c d : ℕ} (ha : a>0) (hb : b>0) (hc : c>0) (hd : d>0)
    (same : encode a b=encode c d) : a=c ∧ b=d := by
  have logs : Nat.log 4 b=Nat.log 4 d := by
    rw [← recover_exp (Nat.log 4 b) (digit a b),← recover_exp (Nat.log 4 d) (digit c d)]
    exact congrArg (fun v : ℕ ↦ v.factorization 2) same
  have scales : scale b=scale d := congrArg (fun j : ℕ ↦ 4^j) logs
  have cancel := same
  unfold encode at cancel
  rw [logs] at cancel
  have dig : digit a b=digit c d := by
    have h := Nat.eq_of_mul_eq_mul_left (show 0<2^Nat.log 4 d by positivity) cancel
    omega
  obtain ⟨b₁,b₂⟩ := scale_bounds hb
  obtain ⟨d₁,d₂⟩ := scale_bounds hd
  rw [scales] at b₁ b₂
  unfold digit at dig
  rw [scales] at dig
  let W := 3*scale d
  have br : b-scale d < W := by dsimp [W]; omega
  have dr : d-scale d < W := by dsimp [W]; omega
  change (a-1)*W+(b-scale d)=(c-1)*W+(d-scale d) at dig
  have residues := congrArg (·%W) dig
  simp only [Nat.add_mod, Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt br,
    Nat.mod_eq_of_lt dr] at residues
  have bd : b=d := by omega
  subst d
  have m : (a-1)*W=(c-1)*W := by omega
  have wpos : 0<W := by dsimp [W,scale]; positivity
  have ac := Nat.eq_of_mul_eq_mul_right wpos m
  exact ⟨by omega,rfl⟩

theorem encode_bound {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    encode a b ≤ 6*(a^2*b^3).sqrt := by
  let t := 2^(Nat.log 4 b)
  have square : scale b=t^2 := by
    dsimp [scale,t]
    rw [← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul,Nat.mul_comm]
  obtain ⟨slo,shi⟩ := scale_bounds hb
  have digits : digit a b < a*(3*scale b) := by
    have split : (a-1)*(3*scale b)+3*scale b=a*(3*scale b) := by
      rw [← Nat.succ_mul, show (a-1).succ=a by omega]
    unfold digit
    omega
  have small : (a*scale b*t)^2 ≤ a^2*b^3 := by
    calc
      _ = a^2*(scale b)^3 := by rw [square]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left slo 3)
  have bound := Nat.le_sqrt'.mpr small
  change t*(2*digit a b+1) ≤ _
  calc
    _ ≤ t*(2*(a*(3*scale b))) := Nat.mul_le_mul_left _ (by omega)
    _ = 6*(a*scale b*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound

/-- There are at most six times the integer square root of X unitary perfect
numbers whose powerful parts are at most X, regardless of the numbers' sizes. -/
theorem count_by_core (X : ℕ) (s : Finset ℕ)
    (hyp : ∀ n∈s, Erdos1052.IsUnitaryPerfect n ∧ core n≤X) :
    s.card≤6*X.sqrt := by
  let f (n : ℕ) := encode (squareBase n) (cubeBase n)
  have into (n : ℕ) (hn : n∈s) : f n∈Finset.Icc 1 (6*X.sqrt) := by
    obtain ⟨pa,pb⟩ := bases_positive n
    have bound := encode_bound pa pb
    rw [split_core] at bound
    apply Finset.mem_Icc.mpr
    refine ⟨?_,bound.trans (Nat.mul_le_mul_left 6 (Nat.sqrt_le_sqrt (hyp n hn).2))⟩
    change 0<2^Nat.log 4 (cubeBase n)*(2*digit (squareBase n) (cubeBase n)+1)
    positivity
  have inj : Set.InjOn f ↑s := by
    intro n hn m hm eq
    obtain ⟨an,bn⟩ := bases_positive n
    obtain ⟨am,bm⟩ := bases_positive m
    obtain ⟨e₁,e₂⟩ := encode_injective an bn am bm eq
    apply core_injective (hyp n hn).1 (hyp m hm).1
    rw [← split_core n,← split_core m,e₁,e₂]
  simpa using Finset.card_le_card_of_injOn f into inj

noncomputable def upTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter Erdos1052.IsUnitaryPerfect

/-- In particular the number of unitary perfect integers at most X is O(sqrt X). -/
theorem count_up_to (X : ℕ) : (upTo X).card≤6*X.sqrt := by
  classical
  apply count_by_core
  intro n hn
  obtain ⟨range,u⟩ := Finset.mem_filter.mp hn
  have bound : n≤X := by have := Finset.mem_range.mp range; omega
  have dvd : core n∣n := by
    use ∏ p∈simple n,p
    exact (split_base u.2.ne').symm.trans (Nat.mul_comm _ _)
  exact ⟨u,(Nat.le_of_dvd u.2 dvd).trans bound⟩

end PrimeCoordinates


namespace PrimeCoordinates

abbrev Unitary := {n : ℕ // Erdos1052.IsUnitaryPerfect n}

def code (n : Unitary) := encode (squareBase n) (cubeBase n)

theorem code_injective : Function.Injective code := by
  intro n m eq
  obtain ⟨a,b⟩ := bases_positive n
  obtain ⟨c,d⟩ := bases_positive m
  obtain ⟨e₁,e₂⟩ := encode_injective a b c d eq
  apply Subtype.ext
  apply core_injective n.prop m.prop
  rw [← split_core n,← split_core m,e₁,e₂]

theorem code_pos (n : Unitary) : 0<code n := by
  unfold code encode
  positivity

theorem code_squared (n : Unitary) : (code n)^2 ≤ 36*core n := by
  obtain ⟨a,b⟩ := bases_positive n
  have h := encode_bound a b
  rw [split_core] at h
  calc
    _ ≤ (6*(core n).sqrt)^2 := Nat.pow_le_pow_left h 2
    _ = 36*(core n).sqrt^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

private theorem sum_with_weight (w : Unitary → ℕ) (positive : ∀ n, 0<w n)
    (bound : ∀ n,(code n)^2≤36*w n) (s : ℝ) (hs : 1/2<s) :
    Summable (fun n : Unitary ↦ 1/(w n : ℝ)^s) := by
  have pSeries : Summable (fun k : ℕ ↦ ((k:ℝ)^(2*s))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have major := (pSeries.comp_injective code_injective).mul_left ((36:ℝ)^s)
  apply Summable.of_nonneg_of_le (fun _ ↦ by positivity) _ major
  intro n
  have p : 0<(w n:ℝ) := by exact_mod_cast positive n
  have k : 0<(code n:ℝ) := by exact_mod_cast code_pos n
  have sq : (code n : ℝ)^2 ≤ 36*(w n:ℝ) := by exact_mod_cast bound n
  change 1/(w n:ℝ)^s ≤ 36^s * ((code n:ℝ)^(2*s))⁻¹
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos p _) (Real.rpow_pos_of_pos k _)).mpr
  rw [one_mul,Real.rpow_mul k.le,Real.rpow_two,← Real.mul_rpow (by norm_num) p.le]
  exact Real.rpow_le_rpow (sq_nonneg _) sq (by linarith)

/-- The sum of reciprocal s-th powers of the powerful parts of all unitary
perfect numbers converges for every real s>1/2. -/
theorem core_series (s : ℝ) (hs : 1/2<s) :
    Summable (fun n : Unitary ↦ 1/((core n:ℝ)^s)) := by
  apply sum_with_weight _ _ code_squared s hs
  intro n
  obtain ⟨a,b⟩ := bases_positive n
  rw [← split_core]
  positivity

/-- The Dirichlet series of the unitary perfect numbers converges for s>1/2. -/
theorem unitary_series (s : ℝ) (hs : 1/2<s) :
    Summable (fun n : Unitary ↦ 1/((n.val:ℝ)^s)) := by
  apply sum_with_weight (fun n ↦ n.val) (fun n ↦ n.prop.2) _ s hs
  intro n
  have dv : core n∣n.val := by
    use ∏ p∈simple n,p
    exact (split_base n.prop.2.ne').symm.trans (Nat.mul_comm _ _)
  exact (code_squared n).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd n.prop.2 dv))

end PrimeCoordinates
