import Mathlib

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
