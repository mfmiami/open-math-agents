import Reciprocity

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
