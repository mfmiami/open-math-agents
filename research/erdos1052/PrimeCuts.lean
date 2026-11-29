import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Prime divisors across a partition of a unitary perfect number

Given a nonempty proper set of prime-power components, let A be their
product, S their unitary divisor sum and T the complementary unitary
divisor sum. The integer gcd(A,T) is at least 2, and its product with
each of S-A and 2A-S is at least A. In particular each proper nonempty
set of prime divisors receives a factor from a component outside it.
-/

namespace PrimeCuts
open Finset

def base (n : ℕ) (U : Finset ℕ) : ℕ := ∏ p∈U, p^n.factorization p

def sigma (n : ℕ) (U : Finset ℕ) : ℕ := ∏ p∈U, (1+p^n.factorization p)

theorem gap_constraint {A C S T : ℕ} (pos : 0<A) (lo : A<S) (more : C<T)
    (balance : S*T=2*A*C) :
    S<2*A ∧ 2≤A.gcd T ∧ A≤A.gcd T*(S-A) ∧ A≤A.gcd T*(2*A-S) := by
  have hi : S<2*A := by
    by_contra! bad
    have := Nat.mul_le_mul_right T bad
    have := Nat.mul_lt_mul_of_pos_left more (by omega : 0<2*A)
    omega
  let g := A.gcd T
  have gp : 0<g := Nat.gcd_pos_of_pos_left T pos
  have div : A∣S*T := by
    rw [balance]
    exact ⟨2*C, by ring⟩
  have cut : A∣g*S := by
    exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr (Nat.mul_comm S T ▸ div)
  have aa : A∣g*A := dvd_mul_left .. 
  have twice : A∣g*(2*A) := by exact ⟨2*g,by ring⟩
  have lower : A≤g*(S-A) := by
    apply Nat.le_of_dvd (Nat.mul_pos gp (by omega))
    rw [Nat.mul_sub]
    exact Nat.dvd_sub cut aa
  have upper : A≤g*(2*A-S) := by
    apply Nat.le_of_dvd (Nat.mul_pos gp (by omega))
    rw [Nat.mul_sub]
    exact Nat.dvd_sub twice cut
  refine ⟨hi,?_,lower,upper⟩
  change 2≤g
  by_contra! small
  have one : g=1 := by omega
  rw [one,Nat.one_mul] at lower
  omega

theorem base_lt_sigma {n : ℕ} {U : Finset ℕ} (sub : U⊆n.primeFactors) (ne : U.Nonempty) :
    base n U < sigma n U := Finset.prod_lt_prod_of_nonempty
      (fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (sub hp)).pos _)
      (fun p hp ↦ by omega) ne

theorem bounds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {U : Finset ℕ}
    (sub : U⊆n.primeFactors) (non : U.Nonempty) (outside : (n.primeFactors \ U).Nonempty) :
    let A := base n U
    let S := sigma n U
    let T := sigma n (n.primeFactors \ U)
    S<2*A ∧ 2≤A.gcd T ∧ A≤A.gcd T*(S-A) ∧ A≤A.gcd T*(2*A-S) := by
  let V := n.primeFactors \ U
  have bind : base n V * base n U=n :=
    (Finset.prod_sdiff sub).trans (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne')
  have sums : sigma n V * sigma n U=2*n :=
    (Finset.prod_sdiff sub).trans (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
  apply gap_constraint (C:=base n V)
  · exact Finset.prod_pos (fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (sub hp)).pos _)
  · exact base_lt_sigma sub non
  · exact base_lt_sigma Finset.sdiff_subset outside
  · calc
      sigma n U * sigma n V = 2*n := (mul_comm _ _).trans sums
      _ = 2*(base n V*base n U) := congrArg (2*·) bind.symm
      _ = _ := by ring

theorem incoming {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {U : Finset ℕ}
    (sub : U⊆n.primeFactors) (non : U.Nonempty) (outside : (n.primeFactors \ U).Nonempty) :
    ∃ p∈U, ∃ q∈n.primeFactors \ U, p∣1+q^n.factorization q := by
  let A := base n U
  let T := sigma n (n.primeFactors \ U)
  have bound : 2≤A.gcd T := (bounds h sub non outside).2.1
  obtain ⟨p,hp,factor⟩ := Nat.exists_prime_and_dvd (by omega : A.gcd T≠1)
  have inA : p∣base n U := factor.trans (Nat.gcd_dvd_left A T)
  have inT : p∣sigma n (n.primeFactors \ U) := factor.trans (Nat.gcd_dvd_right A T)
  obtain ⟨r,hr,div⟩ := (hp.prime.dvd_finsetProd_iff _).mp inA
  have eq : p=r := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (sub hr))).mp
    (hp.dvd_of_dvd_pow div)
  exact ⟨p,eq ▸ hr,(hp.prime.dvd_finsetProd_iff _).mp inT⟩

/-- An edge goes from a prime power to a prime dividing its unitary divisor sum. -/
def supplies (n p q : ℕ) : Prop :=
    p∈n.primeFactors ∧ q∈n.primeFactors ∧ q∣1+p^n.factorization p

theorem strongly_connected {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) :
    Relation.ReflTransGen (supplies n) p q := by
  classical
  by_contra no
  let U := n.primeFactors.filter (fun x ↦ ¬Relation.ReflTransGen (supplies n) p x)
  have sub : U⊆n.primeFactors := Finset.filter_subset _ _
  have out : p∉U := fun hpU ↦ (Finset.mem_filter.mp hpU).2 Relation.ReflTransGen.refl
  obtain ⟨x,hx,y,hy,edge⟩ := incoming h sub ⟨q,Finset.mem_filter.mpr ⟨hq,no⟩⟩
    ⟨p,Finset.mem_sdiff.mpr ⟨hp,out⟩⟩
  have reached : Relation.ReflTransGen (supplies n) p y := by
    by_contra notReached
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,notReached⟩)
  exact (Finset.mem_filter.mp hx).2 (reached.tail ⟨(Finset.mem_sdiff.mp hy).1,sub hx,edge⟩)

end PrimeCuts
#print axioms PrimeCuts.bounds
#print axioms PrimeCuts.strongly_connected
