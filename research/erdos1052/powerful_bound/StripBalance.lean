import PrimePowerBalance

/-! The five-power specialization of the residual prime-set balance. -/
namespace StripBalance
open Finset
def base (S : Finset ℕ) := ∏ p∈S,p
def shifts (S : Finset ℕ) := ∏ p∈S,(p+1)

structure State (b u v used : ℕ) (S : Finset ℕ) : Prop where
  primes : ∀ p∈S, Nat.Prime p
  outside : ∀ p∈S, ¬p∣10
  fresh : ∀ p∈S, ¬p∣used
  balance : u*(1+5^b)*shifts S=v*5^b*base S

namespace State
variable {b u v used : ℕ} {S : Finset ℕ} (st : State b u v used S)
include st

private theorem general : PrimePowerBalance.State 5 b u v used S :=
  ⟨st.primes,st.outside,st.fresh,by decide,st.balance⟩

theorem take {p g U V : ℕ} (mem : p∈S) (gp : 0 < g) (left : u*(p+1)=g*U)
    (right : v*p=g*V) : State b U V (used*p) (S.erase p) := by
  have next := st.general.take mem gp left right
  exact ⟨next.primes,next.outside,next.fresh,next.balance⟩

theorem demand {p : ℕ} (pr : Nat.Prime p) (pu : p∣u) (pv : ¬p∣v) (pf : ¬p∣5) : p∈S :=
  st.general.demand pr pu pv pf

theorem high (vp : 0 < v) (excess : v≤u) : False := st.general.high vp excess

theorem budget : 2^(S.card+1)∣v := st.general.budget

theorem impossible_parity (odd : ¬2∣v) : False := st.general.impossible_parity odd

theorem small_prime {Y k m : ℕ} (yb : Y≤5^b) (cap : ¬2^(k+2)∣v)
    (gap : u*(Y+1)*(m+1)^k < v*Y*m^k) : ∃ p∈S,p < m := st.general.small_prime yb cap gap

theorem option {m p : ℕ} (mem : p∈S) (small : p < m) (qs : List ℕ)
    (table : (List.range m).all (fun q ↦ !CoreRows.checkPrime q || decide (q∣10 ∨ q∣used) || qs.contains q)=true) :
    p∈qs := st.general.option mem small qs table

end State
end StripBalance
#print axioms StripBalance.State.take
#print axioms StripBalance.State.small_prime
#print axioms StripBalance.State.demand
