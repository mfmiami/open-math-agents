import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Primitive prime divisors, reciprocity, and unitary perfect numbers

For an integer base b ≥ 2, a prime realizes every multiplicative order n ≥ 3
except the pair (b,n) = (2,6). This is the classical primitive-prime-divisor
theorem for b^n-1 in this range. The proof uses cyclotomic expansion, the
order criterion in finite fields and the lifting-the-exponent formula.

Consequently, if p^e exactly divides a unitary perfect integer and e > 1,
some odd prime divisor q of that integer satisfies 2e | q-1, apart from
p^e = 2^3. This gives an explicit primorial upper bound for all unitary
perfect numbers with bounded largest prime factor.

When p ≡ 3 modulo 4 and e is odd, each odd prime divisor of p^e+1 is a
quadratic residue modulo p and cannot return a factor p at any exponent.
Distinct divisors of e give distinct such primes. At index one there may
be an exception when p+1 is a power of two. The exact even half-order
criterion is also verified.

The imported reduction supplies the standard product formula for the
unitary divisor sum, from Subbarao and Warren, Unitary perfect numbers,
Canadian Mathematical Bulletin 9 (1966).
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
