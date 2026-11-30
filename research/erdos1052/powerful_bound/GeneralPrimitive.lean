import GeneralCyclo

namespace PrimeFeedback
open Polynomial

theorem order_complement {b n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (dv : p ∣ (phiValue b n).natAbs) :
    orderOf (b:ZMod p) = n / p^(n.factorization p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := n / p^(n.factorization p)
  have nm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn
  let _ : NeZero (m:ZMod p) := ⟨fun eq ↦ nm ((ZMod.natCast_eq_zero_iff m p).mp eq)⟩
  have h := evaluation_root dv
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [← iden] at h
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp h).eq_orderOf.symm

theorem larger_than_other {b n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime)
    (dv : p ∣ (phiValue b n).natAbs) (rn : r ∣ n) (diff : r≠p) : r < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := n / p^(n.factorization p)
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have order : orderOf (b:ZMod p) = m := order_complement hn hp dv
  have z : (b:ZMod p)≠0 := by
    intro eq
    have mp : 0 < m := Nat.ordCompl_pos p hn
    have po := pow_orderOf_eq_one (b:ZMod p)
    rw [order,eq,zero_pow mp.ne'] at po
    exact zero_ne_one po
  have mb : m ∣ p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one z
  rw [← iden] at rn
  have rm : r ∣ m := (hr.dvd_mul.mp rn).resolve_left (fun h ↦ diff ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)))
  have := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) (rm.trans mb)
  omega

theorem nonprimitive_simple {b n p : ℕ} (base : 1<b) (hn : n≠0) (hp : p.Prime) (odd : Odd p)
    (pn : p ∣ n) (dv : p ∣ (phiValue b n).natAbs) : ¬p^2 ∣ (phiValue b n).natAbs := by
  let m := n / p^(n.factorization p)
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpow : p ∣ p^(n.factorization p) := dvd_pow_self p (hp.factorization_pos_of_dvd hn pn).ne'
  obtain ⟨s,hs⟩ := hpow
  rw [hs,mul_assoc] at iden
  have decomp : n / p = s*m := by rw [← iden,Nat.mul_div_cancel_left _ hp.pos]
  have po := pow_orderOf_eq_one (b:ZMod p)
  rw [order_complement hn hp dv] at po
  have one : (b:ZMod p)^(n/p)=1 := by
    rw [decomp,mul_comm s m,pow_mul]
    change ((b:ZMod p)^(n / p^(n.factorization p)))^s=1
    rw [po,one_pow]
  have id2 := Nat.div_mul_cancel pn
  have pos : 0 < n/p := by
    by_contra! zero
    have zz : n/p=0 := by omega
    rw [zz,zero_mul] at id2
    exact hn id2.symm
  simpa only [id2] using odd_geom_square_free base pos hp odd one

/-- For every order n>1 with an odd prime factor, any base b≥3 has a primitive prime
divisor of that order. Only indices twice an odd divisor are used below. -/
theorem witnessed_order {b n : ℕ} (base : 3≤b) (big : 1 < n) (oddpart : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (phiValue b n).natAbs ∧ orderOf (b:ZMod p)=n := by
  let V := (phiValue b n).natAbs
  have low : 2^(Nat.totient n) < V := lt_of_le_of_lt
    (Nat.pow_le_pow_left (by omega : 2 ≤ b-1) _) (sub_one_pow_totient_lt_natAbs_cyclotomic_eval big (by omega : b≠1))
  have gt : 1 < V := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) low
  have hn : n≠0 := by omega
  by_contra! no
  have shared {p : ℕ} (hp : p.Prime) (pv : p∣V) : p∣n := by
    by_contra bad
    have o := order_complement hn hp pv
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
  have ph : p-1 ≤ Nat.totient n := by
    have d := Nat.totient_dvd_of_dvd pn
    rw [Nat.totient_prime hp] at d
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) d
  have small : p < V := by
    have l := (p-1).lt_two_pow_self
    have pp := hp.pos
    exact lt_of_le_of_lt (le_trans (by omega : p ≤ 2^(p-1)) (Nat.pow_le_pow_right (by decide) ph)) low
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
    exact nonprimitive_simple (by omega : 1<b) hn hp (hp.odd_of_ne_two p2) pn pv sq
  have a := larger_than_other hn hp hq pv (shared hq qv) ne
  have opposite := larger_than_other hn hq hp qv pn ne.symm
  omega

end PrimeFeedback
