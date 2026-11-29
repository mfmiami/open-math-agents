import CompletionInverse

/-!
# Odd squarefree completions with at most two prime factors

Write the desired unitary abundancy ratio in lowest terms, v/u>1 with u>1.
If 8 does not divide v, every possible odd squarefree support consists of
one or two primes. The two-prime branch has an exact divisor equation.
-/

namespace SparseCompletion
open Finset

def OddPrime (p : ℕ) : Prop := Nat.Prime p ∧ p≠2

def Represents (u v : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p∈S, OddPrime p) ∧ u*(∏ p∈S, (1+p))=v*∏ p∈S,p

def FactorPair (u v p q : ℕ) : Prop :=
  (((v:ℤ)-u)*p-u)*(((v:ℤ)-u)*q-u)=(u:ℤ)*v

theorem factor_pair_iff {u v p q : ℕ} (lt : u<v) :
    FactorPair u v p q ↔ u*((1+p)*(1+q)) = v*(p*q) := by
  let d : ℤ := (v:ℤ)-u
  have nz : d≠0 := by dsimp [d]; omega
  change (d*p-u)*(d*q-u) = (u:ℤ)*v ↔ _
  have identity : (d*p-u)*(d*q-u)-(u:ℤ)*v =
      d*((v:ℤ)*(p*q)-(u:ℤ)*((1+p)*(1+q))) := by dsimp [d]; ring
  rw [← sub_eq_zero,identity,mul_eq_zero,or_iff_right nz,sub_eq_zero]
  constructor <;> intro eq <;> exact_mod_cast eq.symm

/-- Both factors can be taken to be positive natural divisors of u*v. -/
theorem positive_divisors {u v p q : ℕ} (pos : 0<u) (lt : u<v) :
    FactorPair u v p q ↔ ∃ x y : ℕ, 0<x ∧ 0<y ∧ x*y=u*v ∧
      x+u=(v-u)*p ∧ y+u=(v-u)*q := by
  let d := v-u
  have vd : v=d+u := by dsimp [d]; omega
  constructor
  · intro pair
    have bal := (factor_pair_iff lt).mp pair
    have sum : (d*p)*q=u*(p+q+1) := by rw [vd] at bal; nlinarith only [bal]
    have hp : u<d*p := by
      have h := Nat.mul_lt_mul_of_pos_left (show q<p+q+1 by omega) pos
      rw [←sum] at h
      exact Nat.lt_of_mul_lt_mul_right h
    have hq : u<d*q := by
      have h := Nat.mul_lt_mul_of_pos_left (show p<p+q+1 by omega) pos
      rw [←sum,show d*p*q=d*q*p by ring] at h
      exact Nat.lt_of_mul_lt_mul_right h
    refine ⟨d*p-u,d*q-u,by omega,by omega,?_,Nat.sub_add_cancel hp.le,Nat.sub_add_cancel hq.le⟩
    exact_mod_cast (show ((d*p-u:ℕ):ℤ)*((d*q-u:ℕ):ℤ)=(u:ℤ)*v by
      push_cast [Nat.cast_sub hp.le,Nat.cast_sub hq.le]
      simpa [FactorPair,d,Nat.cast_sub lt.le] using pair)
  · rintro ⟨x,y,_,_,xy,hx,hy⟩
    have px : (((v:ℤ)-u)*p-u)=(x:ℤ) := by
      have h := congrArg (fun t : ℕ ↦ (t:ℤ)) hx
      push_cast [Nat.cast_sub lt.le] at h
      omega
    have py : (((v:ℤ)-u)*q-u)=(y:ℤ) := by
      have h := congrArg (fun t : ℕ ↦ (t:ℤ)) hy
      push_cast [Nat.cast_sub lt.le] at h
      omega
    rw [FactorPair,px,py]
    exact_mod_cast xy

private theorem singleton {u v p : ℕ} (one : 1<u) (cop : u.Coprime v) (prime : Nat.Prime p)
    (bal : u*(1+p)=v*p) : p=u ∧ v=u+1 := by
  have dvd : u∣p := cop.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right u (1+p))
  have eq := ((Nat.dvd_prime prime).mp dvd).resolve_left (by omega)
  subst p
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0<u) (by simpa [Nat.add_comm,Nat.mul_comm] using bal.symm)⟩

theorem sparse_iff {u v : ℕ} (one : 1<u) (lt : u<v) (cop : u.Coprime v) (few : ¬8∣v) :
    (∃ S, Represents u v S) ↔ (OddPrime u ∧ v=u+1) ∨
      ∃ p q, OddPrime p ∧ OddPrime q ∧ p≠q ∧ FactorPair u v p q := by
  constructor
  · rintro ⟨S,primes,bal⟩
    have two := (CompletionInverse.numerator_budget S (by omega : 0<u) primes bal).1
    have card : S.card<3 := by
      by_contra! big
      apply few
      exact (pow_dvd_pow 2 big).trans two
    have non : S.card≠0 := by
      intro zero
      obtain rfl := Finset.card_eq_zero.mp zero
      simp only [Finset.prod_empty,mul_one] at bal
      omega
    rcases (by omega : S.card=1 ∨ S.card=2) with small|large
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp small
      have pr := primes p (by simp)
      simp only [Finset.prod_singleton] at bal
      obtain ⟨rfl,eq⟩ := singleton one cop pr.1 bal
      exact Or.inl ⟨pr,eq⟩
    · obtain ⟨p,q,diff,rfl⟩ := Finset.card_eq_two.mp large
      have first := primes p (by simp)
      have second := primes q (by simp)
      simp only [Finset.prod_insert (by simpa using diff : p∉({q}:Finset ℕ)),
        Finset.prod_singleton] at bal
      exact Or.inr ⟨p,q,first,second,diff,(factor_pair_iff lt).mpr bal⟩
  · rintro (⟨prime,rfl⟩|⟨p,q,first,second,diff,eq⟩)
    · refine ⟨{u},?_,?_⟩
      · intro p hp; exact (Finset.mem_singleton.mp hp) ▸ prime
      · simp [mul_comm,add_comm]
    · refine ⟨{p,q},?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|last
        · exact first
        · exact (Finset.mem_singleton.mp last) ▸ second
      · simpa [diff] using (factor_pair_iff lt).mp eq

theorem single_iff {u v : ℕ} (one : 1<u) (lt : u<v) (cop : u.Coprime v) (few : ¬4∣v) :
    (∃ S, Represents u v S) ↔ OddPrime u ∧ v=u+1 := by
  constructor
  · rintro ⟨S,primes,bal⟩
    have two := (CompletionInverse.numerator_budget S (by omega : 0<u) primes bal).1
    have small : S.card<2 := by
      by_contra! big
      exact few ((pow_dvd_pow 2 big).trans two)
    have non : S.card≠0 := by
      intro zero
      obtain rfl := Finset.card_eq_zero.mp zero
      simp only [Finset.prod_empty,mul_one] at bal
      omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card=1)
    have pr := primes p (by simp)
    simp only [Finset.prod_singleton] at bal
    obtain ⟨rfl,eq⟩ := singleton one cop pr.1 bal
    exact ⟨pr,eq⟩
  · intro single
    exact (sparse_iff one lt cop (fun eight ↦ few ((by decide : 4∣8).trans eight))).mpr (Or.inl single)

example : FactorPair 65 84 5 13 := by unfold FactorPair; decide

end SparseCompletion
#print axioms SparseCompletion.positive_divisors
#print axioms SparseCompletion.sparse_iff
#print axioms SparseCompletion.single_iff
