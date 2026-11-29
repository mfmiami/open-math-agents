import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Unitary perfect numbers with largest prime at most 313

The integers satisfying this condition are 6, 60, 90, 87360 and
146361946186458562560000. Both directions use only ordinary Lean kernel
evaluation. The largest two examples are checked through
their prime factorizations and the unitary divisor sum product formula.

A primitive-divisor argument bounds every prime exponent by 156. Each
local factor must divide twice the primorial of 313 raised to that power,
giving a finite table of possible prime powers. The verified search removes
options whose two product divisibilities fail and examines the remaining
branches. The table, the search and all five examples are checked in Lean.

The complete theorem is small_prime_classification. The final theorem
finite_iff_prime_bound expresses the original finiteness question as the
existence of a uniform bound on the prime factors.

The imported reduction supplies the unitary divisor sum formula from
Subbarao and Warren, Unitary perfect numbers (1966).
-/


namespace PrimeFeedback

theorem power_minus_one {p q e : ℕ} (div : q∣p^e+1) : (p:ZMod q)^e = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (p^e+1) q).mpr div
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem square_output {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p3 : p%4=3) (q2 : q≠2) (he : Odd e) (div : q∣p^e+1) :
    IsSquare (q:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have poweq := power_minus_one div
  have p2 : p≠2 := by omega
  have diff : p≠q := by
    rintro rfl
    have en : e≠0 := by obtain ⟨k,hk⟩ := he; omega
    rw [ZMod.natCast_self,zero_pow en] at poweq
    exact neg_ne_zero.mpr one_ne_zero poweq.symm
  have parity := (hq.eq_two_or_odd.resolve_left q2)
  by_cases q1 : q%4=1
  · have sqneg : IsSquare (-(p:ZMod q)) := by
      obtain ⟨k,hh⟩ := he
      refine ⟨(p:ZMod q)^(k+1),?_⟩
      rw [← pow_add,show k+1+(k+1)=e+1 by omega,pow_succ,poweq,neg_one_mul]
    have n1 : IsSquare (-1:ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have sq : IsSquare (p:ZMod q) := by simpa using n1.mul sqneg
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one q1 p2).mp sq
  · have q3 : q%4=3 := by omega
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three p3 q3 diff).mpr
    intro sq
    have n1 := sq.pow e
    rw [poweq] at n1
    exact ZMod.exists_sq_eq_neg_one_iff.mp n1 q3

theorem nonreturn {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p3 : p%4=3) (q2 : q≠2) (he : Odd e) (div : q∣p^e+1) (f : ℕ) :
    ¬p∣q^f+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro back
  have sq := (square_output hp hq p3 q2 he div).pow f
  rw [power_minus_one back] at sq
  exact ZMod.exists_sq_eq_neg_one_iff.mp sq p3

end PrimeFeedback

namespace PrimeFeedback

/-- When p≡3 mod 4, a nonsquare q returns -1 at the explicit exponent
(p-1)/2, while every power of a nonzero square avoids -1. -/
theorem never_returns_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : p%4=3) (ne : p≠q) :
    (∀ f : ℕ, ¬p∣q^f+1) ↔ IsSquare (q:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have nz := ZMod.prime_ne_zero p q ne
  constructor
  · intro all
    by_contra ns
    have le := (legendreSym.eq_neg_one_iff' p).mpr ns
    have po := legendreSym.eq_pow p (q:ℤ)
    rw [le] at po
    have tr : (q:ZMod p)^(p/2) = -1 := by simpa using po.symm
    apply all (p/2)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [tr,neg_add_cancel]
  · intro sq f dv
    have s := sq.pow f
    rw [power_minus_one dv] at s
    exact ZMod.exists_sq_eq_neg_one_iff.mp s p3

/-- If a primitive output q has order 2d with d even, then q≡1 mod 4.
It can return to p at some exponent exactly when q-1 is not divisible
by 4d. This characterizes both outcomes for every p≡3 mod 4. -/
theorem even_order_criterion {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p3 : p%4=3) (diff : p≠q) (deven : Even d)
    (ord : orderOf (p:ZMod q)=2*d) :
    (∀ f : ℕ, ¬p∣q^f+1) ↔ 4*d∣q-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have nz := ZMod.prime_ne_zero q p diff.symm
  have dv : 2*d ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  obtain ⟨m,rep⟩ := dv
  have qq : q=2*d*m+1 := by have := hq.pos; omega
  obtain ⟨k,dk⟩ := deven
  have q1 : q%4=1 := by
    have h : q=4*(k*m)+1 := by rw [qq,dk]; ring
    omega
  have p2 : p≠2 := by omega
  rw [never_returns_iff hp hq p3 diff,
    ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one q1 p2,
    ZMod.euler_criterion q nz,← orderOf_dvd_iff_pow_eq_one,ord]
  have half : q/2=d*m := by rw [qq,Nat.mul_assoc]; omega
  rw [half,rep]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,by linear_combination 2*hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    nlinarith only [hj]

end PrimeFeedback

namespace PrimeFeedback
open Polynomial Finset

noncomputable def phiValue (b n : ℕ) : ℤ := (cyclotomic n ℤ).eval (b:ℤ)

theorem div_product {b n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, phiValue b d = (b:ℤ)^n-1 := by
  have eq := congrArg (fun f : ℤ[X] ↦ f.eval (b:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simpa [phiValue,eval_prod] using eq

theorem evaluation_root {b n p : ℕ} (dvd : p ∣ (phiValue b n).natAbs) :
    (cyclotomic n (ZMod p)).IsRoot (b:ZMod p) := by
  have d : (p:ℤ) ∣ phiValue b n := Int.natAbs_dvd_natAbs.mp (by simpa using dvd)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  change ((algebraMap ℤ (ZMod p)) ((cyclotomic n ℤ).eval (b:ℤ)))=0 at h
  rw [← eval_map_apply] at h
  simpa [IsRoot.def,map_cyclotomic] using h

theorem geom_dvd {b m p : ℕ} (base : 1<b) (hm : 0 < m) (hp : 1 < p) :
    phiValue b (m*p) ∣ ∑ i ∈ range p, ((b:ℤ)^m)^i := by
  have nd : m*p ∉ m.divisors := by
    intro member
    have le := Nat.le_of_dvd hm (Nat.mem_divisors.mp member).1
    nlinarith only [le, Nat.mul_le_mul_left m (show 2≤p by omega),hm]
  have sub : insert (m*p) m.divisors ⊆ (m*p).divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact Nat.mem_divisors_self _ (Nat.mul_ne_zero hm.ne' (by omega))
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans (dvd_mul_right _ _),by positivity⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (phiValue b) sub
  rw [prod_insert nd,div_product hm,div_product (by positivity)] at h
  have hg : (∑ i ∈ range p, ((b:ℤ)^m)^i)*((b:ℤ)^m-1) = (b:ℤ)^(m*p)-1 := by rw [geom_sum_mul,pow_mul]
  rw [← hg] at h
  have nz : (b:ℤ)^m-1≠0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by exact_mod_cast base) hm.ne'))
  exact (mul_dvd_mul_iff_right nz).mp h

theorem odd_geom_square_free {b m p : ℕ} (base : 1<b) (hm : 0 < m) (hp : p.Prime) (hodd : Odd p)
    (one : (b:ZMod p)^m = 1) : ¬p^2 ∣ (phiValue b (m*p)).natAbs := by
  have dv : (p:ℤ) ∣ (b:ℤ)^m-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [one,sub_self])
  have nd : ¬ (p:ℤ) ∣ (b:ℤ)^m := by
    intro h
    let _ : Fact p.Prime := ⟨hp⟩
    have z : (b:ZMod p)^m=0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((b:ℤ)^m) p).mpr h
    exact one_ne_zero (one.symm.trans z)
  have val := emultiplicity_geom_sum₂_eq_one ((Nat.prime_iff_prime_int).mp hp) hodd dv nd
  simp only [one_pow,mul_one] at val
  intro bad
  have sqdiv : (p:ℤ)^2 ∣ phiValue b (m*p) := Int.natAbs_dvd_natAbs.mp (by simpa using bad)
  have le := pow_dvd_iff_le_emultiplicity.mp (sqdiv.trans (geom_dvd base hm hp.one_lt))
  rw [val] at le
  norm_num at le

end PrimeFeedback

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

namespace PrimeFeedback

theorem odd_factor {n : ℕ} (big : 2<n) (no4 : ¬4∣n) : ∃ q, q.Prime ∧ q≠2 ∧ q∣n := by
  by_cases ev : 2∣n
  · obtain ⟨m,hm⟩ := ev
    have mg : 1 < m := by omega
    refine ⟨m.minFac,Nat.minFac_prime (by omega),?_,(Nat.minFac_dvd m).trans (hm ▸ dvd_mul_left _ _)⟩
    intro eq
    have dv := Nat.minFac_dvd m
    rw [eq] at dv
    obtain ⟨v,hv⟩ := dv
    exact no4 ⟨v,by rw [hm,hv]; ring⟩
  · exact ⟨n.minFac,Nat.minFac_prime (by omega),fun e ↦ ev (e ▸ Nat.minFac_dvd n),Nat.minFac_dvd n⟩

theorem four_not_square_add_one (x : ℕ) : ¬4∣x^2+1 := by
  intro h
  have r := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,Nat.pow_mod] at r
  have l := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> norm_num at r

/-- For b≥2 and k≥1 some odd prime dividing b^(2^k)+1 has exact
multiplicative order 2^(k+1). -/
theorem dyadic_order (b k : ℕ) (base : 2≤b) (pos : 0<k) :
    ∃ q, q.Prime ∧ q≠2 ∧ q∣b^(2^k)+1 ∧ orderOf (b:ZMod q)=2^(k+1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have nz : 0<2^(s+1) := by positivity
  have large : 2<b^(2^(s+1))+1 := by
    have gt := one_lt_pow₀ (show 1<b by omega) nz.ne'
    omega
  have bound : ¬4∣b^(2^(s+1))+1 := by
    rw [pow_succ 2, pow_mul]
    exact four_not_square_add_one _
  obtain ⟨q,hq,odd,dv⟩ := odd_factor large bound
  let _ : Fact q.Prime := ⟨hq⟩
  have h := power_minus_one dv
  have on : (b:ZMod q)^(2^(s+1+1))=1 := by
    rw [pow_succ 2 (s+1),pow_mul,h]
    norm_num
  obtain ⟨t,le,ot⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one on)
  refine ⟨q,hq,odd,dv,?_⟩
  have not : ¬ t ≤ s+1 := by
    intro lt
    have div : orderOf (b:ZMod q) ∣ 2^(s+1) := ot ▸ (pow_dvd_pow 2 lt)
    have equal := orderOf_dvd_iff_pow_eq_one.mp div
    rw [h] at equal
    have two : (2:ZMod q)=0 := by linear_combination -equal
    exact odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)))
  exact ot.trans (congrArg (fun z : ℕ ↦ 2^z) (by omega))

end PrimeFeedback

namespace PrimeFeedback

/-- The multiplicative order n is realized modulo a prime for every
integer base b≥3 and n≥3. Such a prime necessarily divides b^n-1 and
no b^j-1 for 0<j<n. -/
theorem all_orders {b n : ℕ} (base : 3≤b) (big : 3≤n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (b:ZMod q)=n := by
  by_cases odd : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣n
  · obtain ⟨q,hq,_,o⟩ := witnessed_order base (by omega : 1<n) odd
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
    obtain ⟨q,hq,_,_,o⟩ := dyadic_order b t (by omega) pos
    exact ⟨q,hq,o.trans eq.symm⟩

/-- An output with prescribed half-order d divides b^e+1 whenever e/d
is odd. This also covers d=1 when an order-two divisor is available. -/
theorem has_output {b e d : ℕ} (base : 3≤b) (gt : 1<d) (div : d∣e) (odd : Odd (e/d)) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣b^e+1 ∧ orderOf (b:ZMod q)=2*d := by
  obtain ⟨q,hq,o⟩ := all_orders (b:=b) (n:=2*d) base (by omega)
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
  refine ⟨q,hq,by omega,qd.trans ?_,o⟩
  have id := Nat.mul_div_cancel' div
  have h := odd.nat_add_dvd_pow_add_pow (x:=b^d) (y:=1)
  simpa [← pow_mul,id] using h

end PrimeFeedback

namespace PrimeFeedback
open Polynomial

theorem upper_two (m : ℕ) : (phiValue 2 m).natAbs ≤ 3^m.totient := by
  have pos : 0 ≤ phiValue 2 m := cyclotomic_nonneg m (by norm_num : (1:ℤ)≤2)
  have bound := cyclotomic_eval_le_add_one_pow_totient (by norm_num : (1:ℝ)<2) m
  have transfer := cyclotomic.eval_apply (2:ℤ) m (algebraMap ℤ ℝ)
  have h : ((phiValue 2 m:ℤ):ℝ) ≤ (3:ℝ)^m.totient := by
    have cv : ((phiValue 2 m : ℤ):ℝ)=(cyclotomic m ℝ).eval 2 := by
      simpa [phiValue] using transfer.symm
    rw [cv]
    norm_num at bound ⊢
    exact bound
  have cls : ((phiValue 2 m).natAbs:ℤ) ≤ (3:ℤ)^m.totient := by
    rw [Int.natAbs_of_nonneg pos]
    exact_mod_cast h
  exact_mod_cast cls

theorem triple_pow (r : ℕ) (hr : 4≤r) : 3*r+1 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem product_bound {r t : ℕ} (hr : 3≤r) (ht : 1≤t) (extra : r≠3 ∨ 2≤t) :
    r*3^t ≤ (2^r-1)^t := by
  by_cases eq : r=3
  · subst r
    have tt : 2≤t := extra.resolve_left (by simp)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le tt
    rw [hu,pow_add,pow_add]
    norm_num
    have le := Nat.pow_le_pow_left (by decide : 3≤7) u
    omega
  · have base : r*3 ≤ 2^r-1 := by have := triple_pow r (by omega); omega
    calc
      r*3^t ≤ r^t*3^t := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = (r*3)^t := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left base _

/-- For an odd prime divisor r of n, Phi_n(2) exceeds r, apart from
n=6. The estimate compares Phi_m(2^r) and Phi_m(2), with m=n/r. -/
theorem base_two_largest {n r : ℕ} (big : 2<n) (exception : n≠6)
    (pr : r.Prime) (odd : r≠2) (dv : r∣n) : r < (phiValue 2 n).natAbs := by
  have r3 : 3≤r := by have := pr.two_le; omega
  obtain ⟨m,rep⟩ := dv
  have mp : 0 < m := by
    by_contra! z
    have h : m=0 := by omega
    simp [h] at rep
    omega
  by_cases one : m=1
  · have nr : n=r := by simpa [one] using rep
    rw [nr]
    let _ : Fact r.Prime := ⟨pr⟩
    have eq := congrArg (fun f : ℤ[X] ↦ f.eval 2) (cyclotomic_prime_mul_X_sub_one (R:=ℤ) r)
    have er : phiValue 2 r=(2:ℤ)^r-1 := by simpa [phiValue] using eq
    have large : r+1 < 2^r := by
      by_cases small : r=3
      · rw [small]; decide
      · have := triple_pow r (by omega); omega
    have a : (r:ℤ)+1 < (2:ℤ)^r := by exact_mod_cast large
    have rz : (r:ℤ)<((phiValue 2 r).natAbs:ℤ) := by
      rw [er,Int.natAbs_of_nonneg (by omega)]
      omega
    exact_mod_cast rz
  have m2 : 1 < m := by omega
  have nt : 0 < m.totient := Nat.totient_pos.mpr mp
  have extra : r≠3 ∨ 2 ≤ m.totient := by
    by_cases rr : r=3
    · right
      have m3 : 2 < m := by
        by_contra! le
        have mm : m=2 := by omega
        exact exception (by rw [rep,rr,mm])
      obtain ⟨k,hk⟩ := Nat.totient_even m3
      omega
    · exact Or.inl rr
  have grow : (2^r-1)^m.totient < (phiValue (2^r) m).natAbs :=
    sub_one_pow_totient_lt_natAbs_cyclotomic_eval m2 (by have := one_lt_pow₀ (by decide : 1<2) pr.ne_zero; omega)
  have mult := product_bound r3 nt extra
  by_cases shared : r∣m
  · have eq := congrArg (fun f : ℤ[X] ↦ f.eval 2) (cyclotomic_expand_eq_cyclotomic pr shared ℤ)
    have id : phiValue (2^r) m=phiValue 2 n := by simpa [phiValue,expand_eval,rep,Nat.mul_comm] using eq
    rw [← id]
    exact (Nat.le_mul_of_pos_right r (by positivity)).trans_lt (mult.trans_lt grow)
  · have eq := congrArg (fun f : ℤ[X] ↦ f.eval 2) (cyclotomic_expand_eq_cyclotomic_mul pr shared ℤ)
    have id : phiValue (2^r) m=phiValue 2 n*phiValue 2 m := by
      simpa [phiValue,expand_eval,rep,Nat.mul_comm] using eq
    rw [id,Int.natAbs_mul] at grow
    by_contra! le
    have upper := Nat.mul_le_mul le (upper_two m)
    omega

end PrimeFeedback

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

namespace PrimeFeedback
open Finset
open scoped Classical

/-- An odd prime divisor of b+1 has order exactly two modulo itself as
an output of the base b. -/
theorem first_output {b q e : ℕ} (hq : q.Prime) (ne : q≠2) (d : q∣b+1) (he : Odd e) :
    q∣b^e+1 ∧ orderOf (b:ZMod q)=2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have neg : (b:ZMod q) = -1 := by simpa using power_minus_one (e:=1) (by simpa using d)
  refine ⟨d.trans (by simpa using he.nat_add_dvd_pow_add_pow (x:=b) (y:=1)),?_⟩
  have sq : (b:ZMod q)^2=1 := by rw [neg]; norm_num
  have ord := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one sq)
  apply ord.resolve_left
  intro one
  have eq := orderOf_eq_one_iff.mp one
  have two : (2:ZMod q)=0 := by rw [neg] at eq; linear_combination -eq
  exact ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)))

theorem odd_output_divides {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (mem : b∈n.primeFactors) (hq : q.Prime) (q2 : q≠2) (div : q∣b^n.factorization b+1) :
    q∈n.primeFactors := by
  have dv : q∣2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using div : q∣1+b^n.factorization b).trans (Finset.dvd_prod_of_mem _ mem)
  exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp dv).resolve_left (fun x ↦ q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp x)),h.2.ne'⟩

/-- Count only actual odd outputs that divide n. For a source p≡3 mod 4
of odd exponent, all of them are quadratic residues modulo p. -/
noncomputable def residueOutputs (n p : ℕ) := (n.primeFactors.erase 2).filter (fun q ↦
  q∣p^n.factorization p+1 ∧ IsSquare (q:ZMod p))

/-- Every divisor d>1 produces an odd prime of exact half-order d. The
divisor d=1 is included whenever p+1 has an odd prime factor. -/
theorem every_divisor {n p d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (p3 : p%4=3) (odd : Odd (n.factorization p)) (div : d∣n.factorization p)
    (good : 1<d ∨ ∃ q, q.Prime ∧ q≠2 ∧ q∣p+1) :
    ∃ q∈residueOutputs n p, orderOf (p:ZMod q)=2*d := by
  have pos : n.factorization p ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  have pd : p∈n.primeFactors := by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
  have wit : ∃ q, q.Prime ∧ q≠2 ∧ q∣p^n.factorization p+1 ∧ orderOf (p:ZMod q)=2*d := by
    by_cases gt : 1<d
    · exact has_output (by omega) gt div (odd.of_dvd_nat (Nat.div_dvd_of_dvd div))
    · have dp : 0<d := Nat.pos_of_dvd_of_pos div (Nat.pos_of_ne_zero pos)
      have eq : d=1 := by omega
      obtain ⟨q,hq,q2,dv⟩ := good.resolve_left gt
      obtain ⟨o,e⟩ := first_output hq q2 dv odd
      exact ⟨q,hq,q2,o,by simpa [eq] using e⟩
  obtain ⟨q,hq,q2,dv,ord⟩ := wit
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q2,odd_output_divides h pd hq q2 dv⟩,
    dv,square_output hp hq p3 q2 odd dv⟩,ord⟩

/-- The Mersenne exception is exactly the possible missing index d=1. -/
theorem residue_budget {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (p3 : p%4=3) (odd : Odd (n.factorization p)) :
    (n.factorization p).divisors.card ≤ (residueOutputs n p).card +
      (if ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣p+1 then 0 else 1) := by
  classical
  let e := n.factorization p
  have en : e≠0 := by obtain ⟨k,eq⟩ := odd; dsimp [e]; omega
  let D := if ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣p+1 then e.divisors else e.divisors.erase 1
  have exists_q : ∀ d∈D, ∃ q∈residueOutputs n p, orderOf (p:ZMod q)=2*d := by
    intro d hd
    by_cases extra : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣p+1
    · simp only [D,if_pos extra] at hd
      exact every_divisor h hp p3 odd (Nat.mem_divisors.mp hd).1 (Or.inr extra)
    · simp only [D,if_neg extra,Finset.mem_erase] at hd
      have dp := Nat.pos_of_mem_divisors hd.2
      exact every_divisor h hp p3 odd (Nat.mem_divisors.mp hd.2).1 (Or.inl (by omega))
  choose! f mem ord using exists_q
  have count := Finset.card_le_card_of_injOn f (s:=D) (t:=residueOutputs n p) (fun d hd ↦ mem d hd) (by
    intro d hd j hj eq
    have a := ord d hd
    have b := ord j hj
    rw [eq] at a
    omega)
  have o : 1∈e.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,en⟩
  change e.divisors.card ≤ _
  split_ifs with extra
  · simpa [D,extra] using count
  · simp only [D,if_neg extra] at count
    have := Finset.card_erase_add_one o
    omega

end PrimeFeedback

namespace PrimeFeedback
open Finset
open scoped Classical

/-- Each prime exponent e≥2 forces an odd prime divisor at least 2e+1,
except at the dyadic prime power 2³. -/
theorem large_neighbor {n p : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n) (pm : p∈n.primeFactors)
    (large : 1<n.factorization p) (exception : p≠2 ∨ n.factorization p≠3) :
    ∃ q∈n.primeFactors, q≠2 ∧ 2*n.factorization p∣q-1 ∧ 2*n.factorization p+1 ≤ q := by
  have prime := Nat.prime_of_mem_primeFactors pm
  obtain ⟨q,hq,ord⟩ := bang_order (b:=p) (n:=2*n.factorization p) prime.two_le (by omega) (by omega)
  obtain ⟨q2,div,balance⟩ := half_order_output (by omega) hq ord
  have qn := odd_output_divides unitary pm hq q2 div
  have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) balance
  exact ⟨q,qn,q2,balance,by omega⟩

theorem exponent_budget {n L p : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (lg : 3≤L) (bounded : ∀ q∈n.primeFactors, q≤L) :
    n.factorization p ≤ (L-1)/2 ∨ (p=2 ∧ n.factorization p=3) := by
  by_cases small : n.factorization p≤1
  · left; omega
  by_cases special : p=2 ∧ n.factorization p=3
  · exact Or.inr special
  obtain ⟨q,qn,_,_,le⟩ := large_neighbor unitary pm (by omega) (by omega)
  have := bounded q qn
  left; omega

/-- Explicit finite search range in terms of a bound on the largest prime.
For L≥7, the exponent is exactly floor((L-1)/2). -/
theorem primorial_bound {n L : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n) (lg : 3≤L)
    (bounded : ∀ q∈n.primeFactors, q≤L) :
    n ≤ (primorial L)^(max 3 ((L-1)/2)) := by
  let K := max 3 ((L-1)/2)
  have ex (p) (hp : p∈n.primeFactors) : n.factorization p ≤ K := by
    rcases exponent_budget unitary hp lg bounded with h|h <;> dsimp [K] <;> omega
  have sub : n.primeFactors ⊆ (Finset.range (L+1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := bounded p hp; omega),Nat.prime_of_mem_primeFactors hp⟩
  have rad : (∏ p∈n.primeFactors,p) ≤ primorial L := by
    change _ ≤ ∏ p∈(Finset.range (L+1)).filter Nat.Prime,p
    apply Finset.prod_le_prod_of_subset_of_one_le' sub
    intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_lt.le
  calc
    n = ∏ p∈n.primeFactors,p^n.factorization p :=
      (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self unitary.2.ne').symm
    _ ≤ ∏ p∈n.primeFactors,p^K := Finset.prod_le_prod' (fun p hp ↦
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (ex p hp))
    _ = (∏ p∈n.primeFactors,p)^K := Finset.prod_pow ..
    _ ≤ _ := Nat.pow_le_pow_left rad K

end PrimeFeedback

namespace PrimeFeedback.FiniteSearch
open Finset
open scoped Classical

def localSum (p e : ℕ) := if e=0 then 1 else p^e+1

def rowLcm (v : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x::xs => Nat.lcm (v x) (rowLcm v xs)

theorem member_dvd {v : ℕ × ℕ → ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : x∈xs) :
    v x ∣ rowLcm v xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with hx|ht
    · subst x; exact Nat.dvd_lcm_left .. 
    · exact (ih ht).trans (Nat.dvd_lcm_right ..)

inductive Plan where
  | done
  | node (nmax smax : ℕ) (choices : List (ℕ × ℕ)) (tail : Plan)

def Plan.nbound : Plan → ℕ
  | .done => 1
  | .node a _ _ _ => a

def Plan.sbound : Plan → ℕ
  | .done => 1
  | .node _ b _ _ => b

def build : List (List (ℕ × ℕ)) → Plan
  | [] => .done
  | row::rows =>
    let t := build rows
    .node (rowLcm Prod.fst row*t.nbound) (rowLcm Prod.snd row*t.sbound) row t

def realizes : List (List (ℕ × ℕ)) → ℕ → ℕ → Prop
  | [], n,s => n=1 ∧ s=1
  | row::rows, n,s => ∃ z∈row, ∃ m v, realizes rows m v ∧ n=z.1*m ∧ s=z.2*v

theorem bounded {rows : List (List (ℕ × ℕ))} {n s : ℕ} (h : realizes rows n s) :
    n ∣ (build rows).nbound ∧ s ∣ (build rows).sbound := by
  induction rows generalizing n s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨dvd_rfl,dvd_rfl⟩
  | cons row rows ih =>
    obtain ⟨z,hz,m,v,h,rfl,rfl⟩ := h
    obtain ⟨mdiv,vdiv⟩ := ih h
    exact ⟨Nat.mul_dvd_mul (member_dvd (v:=Prod.fst) hz) mdiv,
      Nat.mul_dvd_mul (member_dvd (v:=Prod.snd) hz) vdiv⟩

/-- Check every option that can still satisfy the two product divisibilities. -/
def check (known : List ℕ) : Plan → ℕ → ℕ → Bool
  | .done, n,s => !(s == 2*n) || known.contains n
  | .node a b row tail, n,s =>
    if s ∣ 2*n*a ∧ 2*n ∣ s*b then row.all fun c ↦ check known tail (n*c.1) (s*c.2)
    else true

theorem sound (known : List ℕ) {rows : List (List (ℕ × ℕ))} {m t n s : ℕ}
    (rep : realizes rows m t) (balance : s*t=2*(n*m))
    (ok : check known (build rows) n s=true) : n*m∈known := by
  induction rows generalizing m t n s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := rep
    simp at balance
    simpa [build,check,balance] using ok
  | cons row rows ih =>
    obtain ⟨dm,dt⟩ := bounded rep
    have left : s ∣ 2*n*((build (row::rows)).nbound) :=
      (dvd_mul_right s t).trans (by rw [balance,← Nat.mul_assoc]; exact Nat.mul_dvd_mul_left _ dm)
    have right : 2*n ∣ s*((build (row::rows)).sbound) := by
      apply dvd_trans _ (Nat.mul_dvd_mul_left s dt)
      rw [balance,← Nat.mul_assoc]
      exact dvd_mul_right ..
    have test : ∀ c∈row, check known (build rows) (n*c.1) (s*c.2)=true := by
      change (if _ then row.all _ else true)=true at ok
      rw [if_pos ⟨left,right⟩] at ok
      exact List.all_eq_true.mp ok
    obtain ⟨c,hc,m,t,rep,rfl,rfl⟩ := rep
    have step : (s*c.2)*t=2*((n*c.1)*m) := by simpa only [Nat.mul_assoc] using balance
    simpa only [Nat.mul_assoc] using ih rep step (test c hc)

def choices (p K bound : ℕ) : List (ℕ × ℕ) :=
  ((List.range (K+1)).filter (fun e ↦ decide (localSum p e ∣ 2*bound^K))).map
    (fun e ↦ (p^e,localSum p e))

theorem factor_divides_bound {n L : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (lg : 3≤L)
    (pb : ∀ p∈n.primeFactors,p≤L) :
    n∣(primorial L)^(max 3 ((L-1)/2)) := by
  let K := max 3 ((L-1)/2)
  have ex (p) (hp : p∈n.primeFactors) : n.factorization p≤K := by
    rcases exponent_budget h hp lg pb with h|h <;> dsimp [K] <;> omega
  have sub : n.primeFactors ⊆ (Finset.range (L+1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := pb p hp; omega),Nat.prime_of_mem_primeFactors hp⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne']
  apply dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp ↦ pow_dvd_pow p (ex p hp)))
  change (∏ p∈n.primeFactors,p^K) ∣ (∏ p∈(Finset.range (L+1)).filter Nat.Prime,p)^K
  rw [← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

theorem recorded (ps : List ℕ) (e : ℕ → ℕ) (K b : ℕ)
    (ok : ∀ p∈ps, e p≤K ∧ localSum p (e p)∣2*b^K) :
    realizes (ps.map (fun p ↦ choices p K b))
      ((ps.map (fun p ↦ p^e p)).prod) ((ps.map (fun p ↦ localSum p (e p))).prod) := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨ep,dv⟩ := ok p (by simp)
    refine ⟨(p^e p,localSum p (e p)),?_,_,_,ih (fun q hq ↦ ok q (List.mem_cons_of_mem _ hq)),rfl,rfl⟩
    exact List.mem_map.mpr ⟨e p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true dv⟩,rfl⟩

end PrimeFeedback.FiniteSearch

namespace PrimeFeedback.FiniteSearch

abbrev Rows := List (List (ℕ × ℕ))

/-- Discard a row option if no choices in the other rows can balance it.
A and B bound the products contributed by rows to the left. -/
def clip (n s : ℕ) : Plan → ℕ → ℕ → Rows
  | .done,_,_ => []
  | .node _ _ row tail,A,B =>
    (row.filter (fun c ↦ decide (s*c.2 ∣ (2*n*c.1)*(A*tail.nbound) ∧
      2*n*c.1 ∣ (s*c.2)*(B*tail.sbound)))) ::
      clip n s tail (A*rowLcm Prod.fst row) (B*rowLcm Prod.snd row)

theorem clip_sound {rows : Rows} {n s preN preS A B m t : ℕ} (rep : realizes rows m t)
    (dn : preN∣A) (ds : preS∣B) (bal : s*preS*t=2*n*preN*m) :
    realizes (clip n s (build rows) A B) m t := by
  induction rows generalizing preN preS A B m t with
  | nil => exact rep
  | cons row rows ih =>
    obtain ⟨c,hc,m,t,rest,rfl,rfl⟩ := rep
    obtain ⟨bn,bs⟩ := bounded rest
    have eq : (s*c.2)*(preS*t)=(2*n*c.1)*(preN*m) := by
      calc
        _ = s*preS*(c.2*t) := by ac_rfl
        _ = _ := bal
        _ = _ := by ac_rfl
    have left : s*c.2 ∣ 2*n*c.1*(A*(build rows).nbound) :=
      (dvd_mul_right (s*c.2) (preS*t)).trans
        (eq ▸ Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul dn bn))
    have right : 2*n*c.1 ∣ s*c.2*(B*(build rows).sbound) :=
      (dvd_mul_right (2*n*c.1) (preN*m)).trans
        (eq.symm ▸ Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ds bs))
    refine ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true ⟨left,right⟩⟩,m,t,?_,rfl,rfl⟩
    apply ih rest (Nat.mul_dvd_mul dn (member_dvd (v:=Prod.fst) hc)) (Nat.mul_dvd_mul ds (member_dvd (v:=Prod.snd) hc))
    simpa only [Nat.mul_assoc] using bal

def clips (n s : ℕ) : ℕ → Rows → Rows
  | 0,rows => rows
  | k+1,rows => clips n s k (clip n s (build rows) 1 1)

theorem clips_sound {n s m t : ℕ} (k : ℕ) {rows : Rows} (rep : realizes rows m t)
    (bal : s*t=2*n*m) : realizes (clips n s k rows) m t := by
  induction k generalizing rows with
  | zero => exact rep
  | succ k ih =>
    apply ih
    exact clip_sound rep (dvd_refl 1) (dvd_refl 1) (by simpa using bal)

theorem permutation {xs ys : Rows} (h : xs.Perm ys) {m t : ℕ} :
    realizes xs m t → realizes ys m t := by
  induction h generalizing m t with
  | nil => exact id
  | cons x h ih =>
    rintro ⟨c,hc,m,t,rest,rfl,rfl⟩
    exact ⟨c,hc,m,t,ih rest,rfl,rfl⟩
  | swap x y zs =>
    rintro ⟨c,hc,_,_,⟨d,hd,m,t,rest,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨d,hd,_,_,⟨c,hc,m,t,rest,rfl,rfl⟩,by ac_rfl,by ac_rfl⟩
  | trans _ _ h1 h2 => exact fun v ↦ h2 (h1 v)

def splitRows (known : List ℕ) (next : Rows → ℕ → ℕ → Bool) : Rows → ℕ → ℕ → Bool
  | [],n,s => !(s == 2*n) || known.contains n
  | []::_,_,_ => true
  | [c]::rest,n,s => splitRows known next rest (n*c.1) (s*c.2)
  | (a::b::cs)::rest,n,s => (a::b::cs).all (fun c ↦ next rest (n*c.1) (s*c.2))

theorem split_sound (known : List ℕ) (next : Rows → ℕ → ℕ → Bool)
    (hn : ∀ {r n s m t}, realizes r m t → s*t=2*(n*m) → next r n s=true → n*m∈known)
    {r : Rows} {n s m t : ℕ} (rep : realizes r m t) (bal : s*t=2*(n*m))
    (test : splitRows known next r n s=true) : n*m∈known := by
  induction r generalizing n s m t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := rep
    simp at bal
    simpa [splitRows,bal] using test
  | cons row rest ih =>
    obtain ⟨c,hc,m,t,cover,rfl,rfl⟩ := rep
    have eq : (s*c.2)*t=2*((n*c.1)*m) := by simpa only [Nat.mul_assoc] using bal
    cases row with
    | nil => simp at hc
    | cons a xs =>
      cases xs with
      | nil =>
        have ca : c=a := by simpa using hc
        subst a
        simpa only [Nat.mul_assoc] using ih cover eq test
      | cons b cs =>
        have test' := List.all_eq_true.mp test c hc
        simpa only [Nat.mul_assoc] using hn cover eq test'

def insertRow (x : List (ℕ × ℕ)) : Rows → Rows
  | [] => [x]
  | y::ys => if x.length ≤ y.length then x::y::ys else y::insertRow x ys

theorem insertRow_perm (x : List (ℕ × ℕ)) (xs : Rows) :
    (insertRow x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases h : x.length ≤ y.length
    · simp only [insertRow,if_pos h]; exact List.Perm.refl _
    · simp only [insertRow,if_neg h]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

def bySize : Rows → Rows
  | [] => []
  | x::xs => insertRow x (bySize xs)

theorem bySize_perm (xs : Rows) : (bySize xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertRow_perm x _).trans (ih.cons x)

def fast (known : List ℕ) : ℕ → Rows → ℕ → ℕ → Bool
  | 0,rows,n,s => check known (build rows) n s
  | k+1,rows,n,s =>
    let r := bySize (clips n s 3 rows)
    splitRows known (fast known k) r n s

theorem fast_sound (known : List ℕ) (k : ℕ) {r : Rows} {n s m t : ℕ}
    (rep : realizes r m t) (bal : s*t=2*(n*m)) (test : fast known k r n s=true) : n*m∈known := by
  induction k generalizing r n s m t with
  | zero => exact sound known rep bal test
  | succ k ih =>
    have prim := clips_sound 3 rep (by simpa [Nat.mul_assoc] using bal)
    have reordered := permutation (bySize_perm _).symm prim
    exact split_sound known _ (fun r eq h ↦ ih r eq h) reordered bal test

end PrimeFeedback.FiniteSearch

namespace PrimeFeedback.FiniteSearch
open Finset
open scoped Classical

/-- A verified finite product search yields a classification of unitary
perfect numbers supported on a specified initial interval of primes. -/
theorem classify_fast (depth : ℕ) {L : ℕ} {ps known : List ℕ} {K B : ℕ} (lg : 3≤L)
    (cap : K=max 3 ((L-1)/2)) (prim : B=primorial L) (nd : ps.Nodup)
    (cover : ps.toFinset=(Finset.range (L+1)).filter Nat.Prime)
    (test : fast known depth (ps.map (fun p ↦ choices p K B)) 1 1=true)
    {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (pb : ∀ p∈n.primeFactors,p≤L) : n∈known := by
  classical
  have sub : n.primeFactors ⊆ ps.toFinset := by
    rw [cover]
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := pb p hp; omega),Nat.prime_of_mem_primeFactors hp⟩
  have absent (p : ℕ) (out : p∉n.primeFactors) : n.factorization p=0 := by
    simpa [← Nat.support_factorization,Finsupp.mem_support_iff] using out
  have bn : n∣B^K := prim ▸ cap ▸ factor_divides_bound unitary lg pb
  have valid (p : ℕ) (hp : p∈ps) : n.factorization p≤K ∧ localSum p (n.factorization p)∣2*B^K := by
    by_cases present : p∈n.primeFactors
    · have nz : n.factorization p≠0 := by simpa [← Nat.support_factorization,Finsupp.mem_support_iff] using present
      obtain h|h := exponent_budget unitary present lg pb
      all_goals refine ⟨by rw [cap]; omega,?_⟩
      all_goals
        simp only [localSum,if_neg nz]
        apply dvd_trans _ (Nat.mul_dvd_mul_left 2 bn)
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unitary]
        rw [Nat.add_comm]
        exact Finset.dvd_prod_of_mem _ present
    · simp [absent p present,localSum]
  have nrep : ∏ p∈ps.toFinset,p^n.factorization p=n := by
    calc
      _ = ∏ p∈n.primeFactors,p^n.factorization p :=
        (Finset.prod_subset sub (fun p _ out ↦ by simp [absent p out])).symm
      _ = n := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self unitary.2.ne'
  have srep : ∏ p∈ps.toFinset,localSum p (n.factorization p)=2*n := by
    calc
      _ = ∏ p∈n.primeFactors,localSum p (n.factorization p) :=
        (Finset.prod_subset sub (fun p _ out ↦ by simp [absent p out,localSum])).symm
      _ = _ := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unitary]
        apply Finset.prod_congr rfl
        intro p hp
        have ne : n.factorization p≠0 := by simpa [← Nat.support_factorization,Finsupp.mem_support_iff] using hp
        simp [localSum,ne,Nat.add_comm]
  rw [List.prod_toFinset _ nd] at nrep srep
  have model := recorded ps (n.factorization ·) K B valid
  rw [nrep,srep] at model
  simpa using fast_sound known depth model (by simp) test

end PrimeFeedback.FiniteSearch

namespace PrimeFeedback.FiniteSearch

/- This file specializes the verified prime-power search to a fixed cutoff. -/

def primes313 : List ℕ := [313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def rows313 : List (List (ℕ × ℕ)) := [
  [(1,1),(313,314),(97969,97970)],
  [(1,1),(311,312)],
  [(1,1),(307,308),(94249,94250)],
  [(1,1),(293,294),(85849,85850),(25153757,25153758)],
  [(1,1),(283,284)],
  [(1,1),(281,282)],
  [(1,1),(277,278)],
  [(1,1),(271,272)],
  [(1,1),(269,270)],
  [(1,1),(263,264),(18191447,18191448)],
  [(1,1),(257,258),(16974593,16974594)],
  [(1,1),(251,252),(63001,63002)],
  [(1,1),(241,242),(58081,58082)],
  [(1,1),(239,240),(57121,57122),(13651919,13651920)],
  [(1,1),(233,234),(54289,54290)],
  [(1,1),(229,230)],
  [(1,1),(227,228)],
  [(1,1),(223,224)],
  [(1,1),(211,212),(44521,44522)],
  [(1,1),(199,200)],
  [(1,1),(197,198),(7645373,7645374)],
  [(1,1),(193,194),(37249,37250)],
  [(1,1),(191,192),(36481,36482)],
  [(1,1),(181,182)],
  [(1,1),(179,180),(5735339,5735340)],
  [(1,1),(173,174),(29929,29930),(5177717,5177718)],
  [(1,1),(167,168)],
  [(1,1),(163,164)],
  [(1,1),(157,158),(24649,24650)],
  [(1,1),(151,152)],
  [(1,1),(149,150)],
  [(1,1),(139,140)],
  [(1,1),(137,138)],
  [(1,1),(131,132)],
  [(1,1),(127,128)],
  [(1,1),(113,114)],
  [(1,1),(109,110),(1295029,1295030)],
  [(1,1),(107,108),(11449,11450),(1225043,1225044)],
  [(1,1),(103,104),(1092727,1092728)],
  [(1,1),(101,102),(1030301,1030302)],
  [(1,1),(97,98),(912673,912674)],
  [(1,1),(89,90),(7921,7922)],
  [(1,1),(83,84),(6889,6890)],
  [(1,1),(79,80)],
  [(1,1),(73,74),(5329,5330)],
  [(1,1),(71,72)],
  [(1,1),(67,68)],
  [(1,1),(61,62)],
  [(1,1),(59,60),(205379,205380)],
  [(1,1),(53,54),(2809,2810)],
  [(1,1),(47,48),(2209,2210),(103823,103824)],
  [(1,1),(43,44),(1849,1850),(79507,79508)],
  [(1,1),(41,42),(1681,1682)],
  [(1,1),(37,38),(1369,1370),(50653,50654)],
  [(1,1),(31,32),(961,962),(29791,29792)],
  [(1,1),(29,30),(24389,24390)],
  [(1,1),(23,24),(529,530),(12167,12168),(6436343,6436344)],
  [(1,1),(19,20),(361,362),(6859,6860)],
  [(1,1),(17,18),(289,290),(4913,4914),(1419857,1419858)],
  [(1,1),(13,14),(169,170),(2197,2198)],
  [(1,1),(11,12),(121,122),(1331,1332)],
  [(1,1),(7,8),(49,50),(343,344),(16807,16808),(117649,117650)],
  [(1,1),(5,6),(25,26),(125,126),(625,626)],
  [(1,1),(3,4),(9,10),(27,28),(81,82),(243,244),(729,730),(6561,6562),(19683,19684),(14348907,14348908)],
  [(1,1),(2,3),(4,5),(8,9),(16,17),(32,33),(64,65),(128,129),(256,257),(512,513),(1024,1025),(4096,4097),(16384,16385),(262144,262145)]
]
def known313 : List ℕ := [6,60,90,87360,146361946186458562560000]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rows313_correct : primes313.map (fun p ↦ choices p 156 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210) = rows313 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem verified313 : fast known313 32 rows313 1 1=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem classification313 {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (bounded : ∀ p∈n.primeFactors, p≤313) : n∈known313 :=
  classify_fast 32 (ps:=primes313) (K:=156) (B:=61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210) (by decide) (by decide) (by decide)
    (by decide) (by decide) (rows313_correct.symm ▸ verified313) unitary bounded

end PrimeFeedback.FiniteSearch

namespace PrimeFeedback.FiniteSearch
open Finset

theorem unitary_of_product {n : ℕ} (pos : 0<n)
    (balance : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add pos.ne',balance] at h
  exact ⟨by omega,pos⟩

/-- A list of prime factors certifies a positive integer and its unitary divisor sum. -/
theorem from_prime_list (l : List ℕ) {n L : ℕ} (positive : 0<n) (prod : l.prod=n)
    (primes : l.all (fun p ↦ decide (Nat.Prime p ∧ p≤L))=true)
    (balance : (∏ p∈l.toFinset, (1+p^(l.count p)))=2*n) :
    Erdos1052.IsUnitaryPerfect n ∧ (∀ p∈n.primeFactors,p≤L) := by
  have info (p : ℕ) (hp : p∈l) := of_decide_eq_true (List.all_eq_true.mp primes p hp)
  have perm := Nat.primeFactorsList_unique prod (fun p hp ↦ (info p hp).1)
  have support : l.toFinset=n.primeFactors := by
    ext p
    simpa only [Nat.primeFactors,List.mem_toFinset] using (perm.mem_iff (a:=p))
  have count (p : ℕ) : l.count p=n.factorization p :=
    (perm.count_eq p).trans Nat.primeFactorsList_count_eq
  rw [support] at balance
  simp only [count] at balance
  refine ⟨unitary_of_product positive balance,?_⟩
  intro p hp
  rw [← support,List.mem_toFinset] at hp
  exact (info p hp).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem known_witnesses {n : ℕ} (member : n∈([6,60,90,87360,146361946186458562560000] : List ℕ)) :
    Erdos1052.IsUnitaryPerfect n ∧ (∀ p∈n.primeFactors,p≤313) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact from_prime_list [2,3] (by decide) (by decide) (by decide) (by decide)
  · exact from_prime_list [2,2,3,5] (by decide) (by decide) (by decide) (by decide)
  · exact from_prime_list [2,3,3,5] (by decide) (by decide) (by decide) (by decide)
  · exact from_prime_list [2,2,2,2,2,2,3,5,7,13] (by decide) (by decide) (by decide) (by decide)
  · exact from_prime_list [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,5,5,7,11,13,19,37,79,109,157,313] (by decide) (by decide) (by decide) (by decide)

end PrimeFeedback.FiniteSearch

namespace PrimeFeedback.FiniteSearch

/-- The five known integers are precisely the unitary perfect numbers whose
prime factors are all at most 313. -/
theorem small_prime_classification (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ∧ (∀ p∈n.primeFactors,p≤313) ↔
    n∈([6,60,90,87360,146361946186458562560000] : List ℕ) := by
  exact ⟨fun ⟨u,b⟩ ↦ classification313 u b, known_witnesses⟩

/-- Any further example contains a prime strictly larger than 313. -/
theorem further_example_large_prime {n : ℕ} (u : Erdos1052.IsUnitaryPerfect n)
    (other : n∉([6,60,90,87360,146361946186458562560000] : List ℕ)) :
    ∃ p∈n.primeFactors, 313<p := by
  by_contra! bound
  exact other ((small_prime_classification n).mp ⟨u,bound⟩)

/-- A common upper bound on the prime factors of all unitary perfect numbers
is equivalent to the original finiteness question. -/
theorem finite_iff_prime_bound :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ L : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ p∈n.primeFactors,p≤L := by
  constructor
  · intro finite
    obtain ⟨L,hL⟩ := finite.bddAbove
    exact ⟨L,fun n u p hp ↦ (Nat.le_of_mem_primeFactors hp).trans (hL u)⟩
  · rintro ⟨L,bound⟩
    let M := max 3 L
    apply (Set.finite_le_nat ((primorial M)^(max 3 ((M-1)/2)))).subset
    intro n u
    exact primorial_bound u (le_max_left 3 L)
      (fun p hp ↦ (bound n u p hp).trans (le_max_right 3 L))

end PrimeFeedback.FiniteSearch
