import GeneralPrimitive
import Dyadic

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
