import AxisCollisionCertificates

/-! Balance for one distinguished odd prime power and a residual set of simple odd primes. -/
namespace PrimePowerBalance
open Finset
def base (S : Finset ℕ) := ∏ p∈S,p
def shifts (S : Finset ℕ) := ∏ p∈S,(p+1)

structure State (r b u v used : ℕ) (S : Finset ℕ) : Prop where
  primes : ∀ p∈S, Nat.Prime p
  outside : ∀ p∈S, ¬p∣(2*r)
  fresh : ∀ p∈S, ¬p∣used
  odd : Odd r
  balance : u*(1+r^b)*shifts S=v*r^b*base S

namespace State
variable {r b u v used : ℕ} {S : Finset ℕ} (st : State r b u v used S)
include st

theorem take {p g U V : ℕ} (mem : p∈S) (gp : 0 < g) (left : u*(p+1)=g*U)
    (right : v*p=g*V) : State r b U V (used*p) (S.erase p) := by
  refine ⟨fun q hq ↦ st.primes q (mem_of_mem_erase hq),fun q hq ↦ st.outside q (mem_of_mem_erase hq),?_,st.odd,?_⟩
  · intro q hq bad
    obtain ⟨ne,m⟩ := mem_erase.mp hq
    have div := ((st.primes q m).dvd_mul.mp bad).resolve_left (st.fresh q m)
    exact ne ((Nat.prime_dvd_prime_iff_eq (st.primes q m) (st.primes p mem)).mp div)
  · have eq := st.balance
    rw [base,shifts,←Finset.mul_prod_erase S (fun r : ℕ ↦ r+1) mem,
      ←Finset.mul_prod_erase S (fun r : ℕ ↦ r) mem] at eq
    apply Nat.eq_of_mul_eq_mul_left gp
    calc g*(U*(1+r^b)*shifts (S.erase p)) = (g*U)*(1+r^b)*shifts (S.erase p) := by ring
         _ = (g*V)*r^b*base (S.erase p) := by rw [←left,←right]; unfold shifts base; linear_combination eq
         _ = g*(V*r^b*base (S.erase p)) := by ring

theorem demand {p : ℕ} (pr : Nat.Prime p) (pu : p∣u) (pv : ¬p∣v) (pf : ¬p∣r) : p∈S := by
  have div := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pu (1+r^b)) (shifts S)).trans (dvd_of_eq st.balance)
  have pb := (pr.dvd_mul.mp div).resolve_left (fun d ↦ (pr.dvd_mul.mp d).elim pv (fun pw ↦ pf (pr.dvd_of_dvd_pow pw)))
  obtain ⟨q,hit,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp pb
  exact (Nat.prime_dvd_prime_iff_eq pr (st.primes q hit)).mp d ▸ hit

private theorem base_pos : 0 < base S := Finset.prod_pos (fun p hp ↦ (st.primes p hp).pos)

theorem high (vp : 0 < v) (excess : v ≤ u) : False := by
  have bound : base S ≤ shifts S := Finset.prod_le_prod' (fun p _ ↦ Nat.le_succ p)
  have more : v*r^b < u*(1+r^b) := lt_of_lt_of_le (by rw [Nat.mul_add]; omega : v*r^b < v*(1+r^b)) (Nat.mul_le_mul_right _ excess)
  have strict := Nat.mul_lt_mul_of_pos_right more st.base_pos
  have le := Nat.mul_le_mul_left (u*(1+r^b)) bound
  have eq := st.balance
  omega

theorem budget : 2^(S.card+1)∣v := by
  have divisors : 2^S.card∣shifts S := by
    rw [←Finset.prod_const (s:=S) 2]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ne : p≠2 := by rintro rfl; exact st.outside 2 hp (dvd_mul_right _ _)
    have odd := Nat.odd_iff.mp ((st.primes p hp).odd_of_ne_two ne)
    omega
  have cop : Nat.Coprime 2 (r^b*base S) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro bad
    rcases Nat.prime_two.dvd_mul.mp bad with d|d
    · have od := Nat.odd_iff.mp st.odd
      have dv := Nat.prime_two.dvd_of_dvd_pow d; omega
    · obtain ⟨q,hq,div⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (st.primes q hq)).mp div
      exact st.outside q hq (eq ▸ dvd_mul_right 2 r)
  have odd := Nat.odd_iff.mp (st.odd.pow (n:=b))
  have two : 2∣1+r^b := by omega
  apply (cop.pow_left (S.card+1)).dvd_of_dvd_mul_right
  rw [←Nat.mul_assoc,←st.balance,pow_succ]
  have both := Nat.mul_dvd_mul divisors two
  exact (dvd_mul_of_dvd_right both u).trans (dvd_of_eq (show u*(shifts S*(1+r^b))=u*(1+r^b)*shifts S by ring))

theorem impossible_parity (odd : ¬2∣v) : False :=
  odd ((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans st.budget)

omit st in
private theorem ratio_bound {m k : ℕ} (members : ∀ p∈S,m ≤ p) (slots : S.card ≤ k) :
    shifts S*m^k ≤ base S*(m+1)^k := by
  have initial : shifts S*m^S.card ≤ base S*(m+1)^S.card := by
    rw [shifts,base,Finset.prod_mul_pow_card,Finset.prod_mul_pow_card]
    apply Finset.prod_le_prod'
    intro p hp
    have le := members p hp
    nlinarith
  obtain ⟨e,rep⟩ := Nat.exists_eq_add_of_le slots
  rw [rep,pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul initial (Nat.pow_le_pow_left (Nat.le_succ m) _)

theorem small_prime {Y k m : ℕ} (yb : Y ≤ r^b) (cap : ¬2^(k+2)∣v)
    (gap : u*(Y+1)*(m+1)^k < v*Y*m^k) : ∃ p∈S,p < m := by
  by_contra! large
  have slots : S.card ≤ k := by
    by_contra! bad
    exact cap ((Nat.pow_dvd_pow 2 (by omega : k+2 ≤ S.card+1)).trans st.budget)
  have ratio := ratio_bound large slots
  have mul : (v*r^b*m^k)*base S ≤ (u*(1+r^b)*(m+1)^k)*base S := by
    calc _ = (v*r^b*base S)*m^k := by ring
         _ = u*(1+r^b)*(shifts S*m^k) := by rw [←st.balance]; ring
         _ ≤ u*(1+r^b)*(base S*(m+1)^k) := Nat.mul_le_mul_left _ ratio
         _ = _ := by ring
  have lower := Nat.le_of_mul_le_mul_right mul st.base_pos
  have top : (1+r^b)*Y ≤ (Y+1)*r^b := by nlinarith
  have low := Nat.mul_le_mul_right Y lower
  have mid := Nat.mul_le_mul_left (u*(m+1)^k) top
  have rp : 0 < r := by have := Nat.odd_iff.mp st.odd; omega
  have high' := Nat.mul_lt_mul_of_pos_right gap (by positivity : 0 < r^b)
  nlinarith only [low,mid,high']

theorem option {m p : ℕ} (mem : p∈S) (small : p < m) (qs : List ℕ)
    (table : (List.range m).all (fun q ↦ !CoreRows.checkPrime q || decide (q∣(2*r) ∨ q∣used) || qs.contains q)=true) :
    p∈qs := by
  have h := List.all_eq_true.mp table p (List.mem_range.mpr small)
  simpa only [AxisCollisionCertificates.check_complete (st.primes p mem),Bool.not_true,Bool.false_or,
    decide_eq_false (not_or.mpr ⟨st.outside p mem,st.fresh p mem⟩),List.contains_iff_mem] using h

end State
end PrimePowerBalance
#print axioms PrimePowerBalance.State.take
#print axioms PrimePowerBalance.State.small_prime
#print axioms PrimePowerBalance.State.demand
