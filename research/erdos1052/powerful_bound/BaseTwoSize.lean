import GeneralCyclo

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
