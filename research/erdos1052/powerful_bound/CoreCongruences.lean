import PeelingTheory

/-!
# Residue classes excluded by repeated prime divisors

A simple prime q forces each odd prime power in 1+q into n. If p² divides
1+q, this puts p² in the powerful part. The general obstruction below gives
infinite excluded exponent classes for powerful parts supported on 2 and 5.
-/

namespace CoreCongruences
open Finset PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

theorem square_dvd_core {n p : ℕ} (nz : n≠0) (hp : Nat.Prime p) (sq : p^2∣n) :
    p^2∣core n := by
  have high := (hp.pow_dvd_iff_le_factorization nz).mp sq
  have pf : p∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have mem : p∈repeated n := Finset.mem_filter.mpr ⟨pf,by omega⟩
  have ex := factorization_ppart (repeated_sub n) p
  change (core n).factorization p=_ at ex
  rw [if_pos mem] at ex
  exact (hp.pow_dvd_iff_le_factorization (ppart_ne_zero (repeated_sub n))).mpr (ex.symm ▸ high)

private theorem shift_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (mem : q∈n.primeFactors) :
    1+q^n.factorization q∣2*n :=
  (Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^n.factorization p) mem).trans (dvd_of_eq (prod_eq_two_mul h))

/-- An odd prime square dividing 1+q forces a repeated prime component
whenever q divides a unitary perfect number. -/
theorem square_transition {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (odd : ¬p∣2) (mem : q∣n)
    (edge : p^2∣1+q) : q^2∣core n ∨ p^2∣core n := by
  by_cases sq : q^2∣n
  · exact Or.inl (square_dvd_core h.2.ne' hq sq)
  · have small : ¬2≤n.factorization q := fun ge ↦ sq ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr ge)
    have pos := hq.factorization_pos_of_dvd h.2.ne' mem
    have shift := shift_dvd h (Nat.mem_primeFactors.mpr ⟨hq,mem,h.2.ne'⟩)
    rw [show n.factorization q=1 by omega,pow_one] at shift
    have cop : Nat.Coprime (p^2) 2 := (hp.coprime_iff_not_dvd.mpr odd).pow_left 2
    exact Or.inr (square_dvd_core h.2.ne' hp (cop.dvd_of_dvd_mul_left (edge.trans shift)))

private theorem outside {p : ℕ} (hp : Nat.Prime p) (avoid : ¬p∣10) (a b : ℕ) :
    ¬p∣2^a*5^b := by
  intro div
  rcases hp.dvd_mul.mp div with x|x
  · exact avoid ((hp.dvd_of_dvd_pow x).trans (by decide : 2∣10))
  · exact avoid ((hp.dvd_of_dvd_pow x).trans (by decide : 5∣10))

private theorem two_shift {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (apos : 0<a) : 1+2^a∣2*n := by
  have power : (core n).factorization 2=a := by
    rw [same,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
        Nat.prime_two.factorization_pow,(by decide : Nat.Prime 5).factorization_pow]
    simp
  have present : 2∈(core n).primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,power]; omega
  have eqpf := primeFactors_ppart (repeated_sub n)
  have rpt : 2∈repeated n := eqpf ▸ present
  have fact := factorization_ppart (repeated_sub n) 2
  change (core n).factorization 2=_ at fact
  rw [if_pos rpt] at fact
  have shift := shift_dvd h (repeated_sub n rpt)
  rw [← fact,power] at shift
  exact shift

/-- Any suitable edge p² | 1+q excludes this family as soon as q | 1+2^a. -/
theorem exclude {n a b p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (apos : 0<a) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (pout : ¬p∣10) (qout : ¬q∣10) (edge : p^2∣1+q) (seed : q∣1+2^a) : False := by
  have shift := two_shift h same apos
  have oddq : ¬q∣2 := fun d ↦ qout (d.trans (by decide : 2∣10))
  have oddp : ¬p∣2 := fun d ↦ pout (d.trans (by decide : 2∣10))
  have qn := (hq.dvd_mul.mp (seed.trans shift)).resolve_left oddq
  rcases square_transition h hp hq oddp qn edge with sq|sq
  · exact outside hq qout a b (same ▸ (dvd_pow_self q (by decide : 2≠0)).trans sq)
  · exact outside hp pout a b (same ▸ (dvd_pow_self p (by decide : 2≠0)).trans sq)

private theorem exclude_square {n a b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (apos : 0<a) (hp : Nat.Prime p)
    (pout : ¬p∣10) (seed : p^2∣1+2^a) : False := by
  have odd : ¬p∣2 := fun d ↦ pout (d.trans (by decide : 2∣10))
  have cop := (hp.coprime_iff_not_dvd.mpr odd).pow_left 2
  have sq := square_dvd_core h.2.ne' hp (cop.dvd_of_dvd_mul_left (seed.trans (two_shift h same apos)))
  exact outside hp pout a b (same ▸ (dvd_pow_self p (by decide : 2≠0)).trans sq)

private theorem seed_period {a m r q : ℕ} (residue : a%m=r)
    (period : (2:ℕ)^m ≡ 1 [MOD q]) (initial : q∣1+2^r) : q∣1+2^a := by
  have poweq : (2:ℕ)^a ≡ 2^r [MOD q] := calc
    _ = 2^(r+m*(a/m)) := by rw [←residue,Nat.mod_add_div]
    _ = 2^r*(2^m)^(a/m) := by rw [pow_add,pow_mul]
    _ ≡ 2^r*1^(a/m) [MOD q] := (period.pow _).mul_left _
    _ = _ := by simp
  exact Nat.modEq_zero_iff_dvd.mp ((poweq.add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr initial))

/-- Five infinite exclusions, with no upper bound on either exponent. -/
theorem excluded_classes {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%6≠3 ∧ a%8≠4 ∧ a%52≠26 ∧ a%48≠24 ∧ a%106≠53 := by
  refine ⟨fun r ↦ ?_,fun r ↦ ?_,fun r ↦ ?_,fun r ↦ ?_,fun r ↦ ?_⟩
  · exact exclude_square (p:=3) h same (by omega) (by decide) (by decide)
      (seed_period r (by decide) (by decide))
  · exact exclude (p:=3) (q:=17) h same (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (seed_period r (by decide) (by decide))
  · exact exclude (p:=3) (q:=53) h same (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (seed_period r (by decide) (by decide))
  · exact exclude (p:=7) (q:=97) h same (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (seed_period r (by decide) (by decide))
  · exact exclude (p:=3) (q:=107) h same (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (seed_period r (by decide) (by decide))


/-- Turn the five exclusions into six disjoint classes by removing their one overlap. -/
def forbidden (a : ℕ) : Prop :=
  a%6=3 ∨ a%8=4 ∨ a%52=26 ∨ a%48=24 ∨ a%318=53 ∨ a%318=265

instance : DecidablePred forbidden := fun _a ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

theorem avoid_forbidden {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (eq : core n=2^a*5^b) :
    ¬forbidden a := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := excluded_classes h eq
  unfold forbidden
  omega

private theorem count_residue (m r k : ℕ) (hr : r < m) :
    Nat.count (fun i ↦ i%m=r) (k*m)=k := by
  have one : Nat.count (fun i ↦ i%m=r) m=1 := by
    rw [Nat.count_eq_card_filter_range]
    have singleton : (Finset.range m).filter (fun i ↦ i%m=r)={r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨lt,eq⟩; rwa [Nat.mod_eq_of_lt lt] at eq
      · rintro rfl; exact ⟨hr,Nat.mod_eq_of_lt hr⟩
    rw [singleton,Finset.card_singleton]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.count_add,ih]
    simp only [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,one]

private theorem count_union (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (apart : ∀ i, ¬(P i ∧ Q i)) (n : ℕ) :
    Nat.count (fun i ↦ P i ∨ Q i) n=Nat.count P n+Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ,ih]
    have := apart n
    by_cases a : P n <;> by_cases b : Q n <;> simp_all <;> omega

private theorem count_agrees (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (agree : ∀ i, P i ↔ Q i) (n : ℕ) : Nat.count P n=Nat.count Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,Nat.count_succ,ih]
    by_cases h : P n
    · rw [if_pos h,if_pos ((agree n).mp h)]
    · rw [if_neg h,if_neg (fun hq ↦ h ((agree n).mpr hq))]

attribute [local irreducible] Nat.count

/-- Exactly 11,179 exponents in each full period satisfy these exclusions. -/
theorem excluded_per_period (j : ℕ) :
    Nat.count (fun i ↦ forbidden (33072*j+i)) 33072=11179 := by
  have shift : Nat.count (fun i ↦ forbidden (33072*j+i)) 33072=Nat.count forbidden 33072 := by
    apply count_agrees
    intro i; unfold forbidden; omega
  rw [shift]
  change Nat.count (fun i : ℕ ↦ i%6=3 ∨ i%8=4 ∨ i%52=26 ∨ i%48=24 ∨ i%318=53 ∨ i%318=265) 33072=11179
  have u0 := count_union (fun i ↦ i%6=3)
    (fun i ↦ i%8=4 ∨ i%52=26 ∨ i%48=24 ∨ i%318=53 ∨ i%318=265) (by intro i; omega) 33072
  have u1 := count_union (fun i ↦ i%8=4)
    (fun i ↦ i%52=26 ∨ i%48=24 ∨ i%318=53 ∨ i%318=265) (by intro i; omega) 33072
  have u2 := count_union (fun i ↦ i%52=26)
    (fun i ↦ i%48=24 ∨ i%318=53 ∨ i%318=265) (by intro i; omega) 33072
  have u3 := count_union (fun i ↦ i%48=24)
    (fun i ↦ i%318=53 ∨ i%318=265) (by intro i; omega) 33072
  have u4 := count_union (fun i ↦ i%318=53)
    (fun i ↦ i%318=265) (by intro i; omega) 33072
  rw [u0,u1,u2,u3,u4]
  rw [count_residue 6 3 5512 (by decide),count_residue 8 4 4134 (by decide),
    count_residue 52 26 636 (by decide),count_residue 48 24 689 (by decide),
    count_residue 318 53 104 (by decide),count_residue 318 265 104 (by decide)]

end CoreCongruences
#print axioms CoreCongruences.square_transition
#print axioms CoreCongruences.excluded_classes

#print axioms CoreCongruences.avoid_forbidden
#print axioms CoreCongruences.excluded_per_period
