import SparseCompletion

/-!
# A finite divisor test for an odd squarefree tail

Find the two possible primes from a divisor x of u*v and its complementary
divisor. Division by v-u recovers each candidate. The two multiplication
checks keep just the exact quotients.
-/

namespace SparseCompletion

def fromDivisor (u v x : ℕ) : ℕ := (x+u)/(v-u)

def Fits (u v x : ℕ) : Prop :=
  let y:=u*v/x
  let p:=fromDivisor u v x
  let q:=fromDivisor u v y
  Nat.Prime p ∧ p≠2 ∧ Nat.Prime q ∧ q≠2 ∧ p≠q ∧ (v-u)*p=x+u ∧ (v-u)*q=y+u

instance (u v x : ℕ) : Decidable (Fits u v x) := by unfold Fits; infer_instance

def accepts (u v : ℕ) : Bool :=
  decide (Nat.Prime u ∧ u≠2 ∧ v=u+1) ||
    decide (((u*v).divisors.filter (Fits u v)).Nonempty)

theorem checked_iff {u v : ℕ} (one : 1<u) (lt : u<v) (cop : u.Coprime v) (few : ¬8∣v) :
    accepts u v=true ↔ ∃ S, Represents u v S := by
  have pos : 0<u := by omega
  have delta : 0<v-u := by omega
  have uv := Nat.mul_pos pos (lt_trans pos lt)
  rw [accepts,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,sparse_iff one lt cop few]
  apply or_congr
  · simp only [OddPrime,and_assoc]
  · constructor
    · rintro ⟨x,hx⟩
      obtain ⟨mem,fits⟩ := Finset.mem_filter.mp hx
      have dvd := (Nat.mem_divisors.mp mem).1
      have xp : 0<x := Nat.pos_of_dvd_of_pos dvd uv
      have yp : 0<u*v/x := Nat.div_pos (Nat.le_of_dvd uv dvd) xp
      obtain ⟨pp,podd,qp,qodd,diff,eqp,eqq⟩ := fits
      refine ⟨fromDivisor u v x,fromDivisor u v (u*v/x),⟨pp,podd⟩,⟨qp,qodd⟩,diff,?_⟩
      exact (positive_divisors pos lt).mpr ⟨x,_,xp,yp,
        by rw [Nat.mul_comm x,Nat.div_mul_cancel dvd],eqp.symm,eqq.symm⟩
    · rintro ⟨p,q,pp,qp,diff,pair⟩
      obtain ⟨x,y,xp,_,xy,hx,hy⟩ := (positive_divisors pos lt).mp pair
      have div : x∣u*v := ⟨y,xy.symm⟩
      have complement : u*v/x=y := by rw [←xy,Nat.mul_div_cancel_left _ xp]
      have dp : fromDivisor u v x=p := by rw [fromDivisor,hx,Nat.mul_div_cancel_left _ delta]
      have dq : fromDivisor u v y=q := by rw [fromDivisor,hy,Nat.mul_div_cancel_left _ delta]
      refine ⟨x,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨div,uv.ne'⟩,?_⟩⟩
      unfold Fits
      simp only [complement,dp,dq]
      exact ⟨pp.1,pp.2,qp.1,qp.2,diff,hx.symm,hy.symm⟩

example : accepts 65 84=true := by decide +kernel
example : accepts 11 14=false := by decide +kernel
end SparseCompletion
#print axioms SparseCompletion.checked_iff
