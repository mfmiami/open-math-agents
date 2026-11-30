import Mathlib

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
