import AllOrders
import BaseTwoSize

namespace PrimeFeedback
open Polynomial

theorem order_two_oddpart {n : ℕ} (big : 2<n) (exception : n≠6)
    (oddpart : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (phiValue 2 n).natAbs ∧ orderOf (2:ZMod p)=n := by
  let V := (phiValue 2 n).natAbs
  have gt : 1 < V := sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<n) (by decide : 2≠1)
  have hn : n≠0 := by omega
  by_contra! no
  have shared {p : ℕ} (hp : p.Prime) (pv : p∣V) : p∣n := by
    by_contra bad
    have o := order_complement (b:=2) hn hp pv
    rw [Nat.factorization_eq_zero_of_not_dvd bad,pow_zero,Nat.div_one] at o
    exact no p hp pv o
  let p := V.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pv : p∣V := Nat.minFac_dvd V
  have pn := shared hp pv
  obtain ⟨r,hr,r2,rn⟩ := oddpart
  have p2 : p≠2 := by
    rintro eq
    have cmp := larger_than_other hn hp hr pv rn (by omega)
    have := hr.two_le
    omega
  have small : p < V := base_two_largest big exception hp p2 pn
  obtain ⟨w,hw⟩ := pv
  have pv : p∣V := ⟨w,hw⟩
  have wg : 1 < w := by
    by_contra! le
    interval_cases w <;> simp_all
  let q := w.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qw : q∣w := Nat.minFac_dvd w
  have qv : q∣V := qw.trans (hw ▸ dvd_mul_left _ _)
  have ne : q≠p := by
    intro eq
    obtain ⟨t,ht⟩ := qw
    have sq : p^2 ∣ V := ⟨t,by rw [hw,ht,eq]; ring⟩
    exact nonprimitive_simple (by decide : 1<2) hn hp (hp.odd_of_ne_two p2) pn pv sq
  have a := larger_than_other hn hp hq pv (shared hq qv) ne
  have opposite := larger_than_other hn hq hp qv pn ne.symm
  omega

/-- Bang's theorem for b^n-1 at all orders n≥3: the unique exception
is the pair (2,6). -/
theorem bang_order {b n : ℕ} (base : 2≤b) (big : 3≤n) (exception : b≠2 ∨ n≠6) :
    ∃ q : ℕ, q.Prime ∧ orderOf (b:ZMod q)=n := by
  by_cases nt : b=2
  swap
  · exact all_orders (by omega) big
  subst b
  by_cases odd : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣n
  · obtain ⟨q,hq,_,o⟩ := order_two_oddpart (by omega : 2<n) (exception.resolve_left (by simp)) odd
    exact ⟨q,hq,o⟩
  · have eq : n=2^n.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun {r} hr hd ↦ by by_contra ne; exact odd ⟨r,hr,ne,hd⟩)
    generalize n.primeFactorsList.length = t at eq
    obtain _|t := t
    · simp at eq
      omega
    have pos : 0<t := by
      by_contra! h
      have z : t=0 := by omega
      rw [z] at eq
      norm_num at eq
      omega
    obtain ⟨q,hq,_,_,o⟩ := dyadic_order 2 t (by decide) pos
    exact ⟨q,hq,o.trans eq.symm⟩

theorem half_order_output {b q d : ℕ} (gt : 0<d) (hq : q.Prime) (o : orderOf (b:ZMod q)=2*d) :
    q≠2 ∧ q∣b^d+1 ∧ 2*d∣q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have nz : (b:ZMod q)≠0 := by
    intro eq
    have t := pow_orderOf_eq_one (b:ZMod q)
    rw [o,eq,zero_pow (by omega : 2*d≠0)] at t
    exact zero_ne_one t
  have bound := ZMod.orderOf_dvd_card_sub_one nz
  rw [o] at bound
  have qbig : 2*d≤q-1 := Nat.le_of_dvd (by have := hq.two_le; omega) bound
  have s : ((b:ZMod q)^d)^2=1 := by
    rw [← pow_mul,mul_comm d 2,← o,pow_orderOf_eq_one]
  have ne : (b:ZMod q)^d≠1 := by
    intro eq
    have dvd := orderOf_dvd_iff_pow_eq_one.mpr eq
    rw [o] at dvd
    have h := Nat.le_of_dvd (by omega) dvd
    omega
  have neg := (sq_eq_one_iff.mp s).resolve_left ne
  have qd : q∣b^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [neg,neg_add_cancel]
  exact ⟨by omega,qd,bound⟩

theorem six_exception : ¬∃ q : ℕ, q.Prime ∧ orderOf (2:ZMod q)=6 := by
  rintro ⟨q,hq,o⟩
  have ⟨_,div,ord⟩ := half_order_output (b:=2) (d:=3) (by decide) hq o
  have div9 : q∣3^2 := by norm_num at div ⊢; exact div
  have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow div9)
  subst q
  norm_num at ord

end PrimeFeedback
