import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Lucas certificates with modular powers evaluated by binary exponentiation. -/

namespace FinitePrimeCertificates

def binaryPower {M : Type*} [Monoid M] : ℕ → M → ℕ → M
  | 0,_,_ => 1
  | k+1,a,e =>
    if e=0 then 1 else
      let v := binaryPower k (a*a) (e/2)
      if e%2=0 then v else v*a

theorem binaryPower_eq {M : Type*} [Monoid M] (k : ℕ) (a : M) (e : ℕ) (cap : e<2^k) :
    binaryPower k a e=a^e := by
  induction k generalizing a e with
  | zero =>
    have z : e=0 := by simpa using cap
    simp [binaryPower,z]
  | succ k ih =>
    rw [pow_succ] at cap
    rw [binaryPower]
    split
    next z => simp [z]
    next =>
      rw [ih _ _ (by omega),←pow_two,←pow_mul]
      split
      next even => rw [show 2*(e/2)=e by omega]
      next odd => rw [←pow_succ,show 2*(e/2)+1=e by omega]

abbrev Factors := List (ℕ × ℕ)

def product : Factors → ℕ
  | [] => 1
  | (q,e)::rs => q^e*product rs

def primeBases : Factors → Prop
  | [] => True
  | (q,_)::rs => q.Prime ∧ primeBases rs

private theorem occurs {q : ℕ} (prime : q.Prime) (fs : Factors) (bases : primeBases fs)
    (div : q∣product fs) : ∃ e, (q,e)∈fs := by
  induction fs with
  | nil => exact (prime.not_dvd_one div).elim
  | cons row rest ih =>
    obtain ⟨r,e⟩ := row
    rcases prime.dvd_mul.mp div with left|right
    · have eq := (Nat.prime_dvd_prime_iff_eq prime bases.1).mp (prime.dvd_of_dvd_pow left)
      exact ⟨e,by simp [eq]⟩
    · obtain ⟨v,hv⟩ := ih bases.2 right
      exact ⟨v,List.mem_cons_of_mem _ hv⟩

def check (p a k : ℕ) (fs : Factors) : Bool :=
  decide (1<p ∧ p<2^k ∧ product fs=p-1) &&
  decide (binaryPower k (a : ZMod p) (p-1)=1) &&
  fs.all (fun f ↦ decide (binaryPower k (a : ZMod p) ((p-1)/f.1)≠1))

theorem certify (p a k : ℕ) (fs : Factors) (bases : primeBases fs) (ok : check p a k fs=true) : p.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,cap,prod⟩,full⟩,all⟩ := ok
  apply lucas_primality p (a : ZMod p)
  · rwa [binaryPower_eq _ _ _ (by omega)] at full
  · intro q qp div
    obtain ⟨e,mem⟩ := occurs qp fs bases (prod ▸ div)
    have test := of_decide_eq_true (List.all_eq_true.mp all (q,e) mem)
    have bound := Nat.div_le_self (p-1) q
    simpa only [binaryPower_eq _ _ _ (by omega : (p-1)/q<2^k)] using test

end FinitePrimeCertificates
#print axioms FinitePrimeCertificates.certify
