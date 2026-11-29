import DensityModuli

/-!
# A prime witness for an odd prime divisor of an exponent

For odd d, the integer (1+z^d)/(1+z) is the geometric sum at −z.
Its value modulo 3 forces a prime that is 2 modulo 3 when both z and d
are 2 modulo 3. Such a prime determines d uniquely.
-/

namespace PrimeQuotients
open Finset

def quotient (z d : ℕ) := (1+z^d)/(1+z)

theorem equation {z d : ℕ} (odd : Odd d) : quotient z d*(1+z)=1+z^d := by
  have h := odd.nat_add_dvd_pow_add_pow z 1
  rw [one_pow,Nat.add_comm z 1,Nat.add_comm (z^d) 1] at h
  exact Nat.div_mul_cancel h

private theorem integral_sum {z d : ℕ} (odd : Odd d) :
    (quotient z d:ℤ)=∑ i∈range d, (-(z:ℤ))^i := by
  have eq := equation (z:=z) odd
  have cast : (quotient z d:ℤ)*(1+(z:ℤ))=1+(z:ℤ)^d := by exact_mod_cast eq
  have geom := geom_sum_mul_neg (-(z:ℤ)) d
  rw [odd.neg_pow] at geom
  apply mul_right_cancel₀ (show (1+(z:ℤ))≠0 by positivity)
  rw [cast]
  simpa using geom.symm

theorem residue_sum (r : ℕ) {z d : ℕ} (odd : Odd d) :
    (quotient z d:ZMod r)=∑ i∈range d, (-(z:ZMod r))^i := by
  simpa using congrArg (Int.castRingHom (ZMod r)) (integral_sum (z:=z) odd)

private theorem no_two {z d : ℕ} (odd : Odd d) : ¬2∣quotient z d := by
  intro dvd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have sum := residue_sum 2 (z:=z) odd
  have dz : (d:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff' d 1 2).mpr (Nat.odd_iff.mp odd)
  by_cases even : (z:ZMod 2)=0
  · have eq := equation (z:=z) odd
    have cast := congrArg (Nat.castRingHom (ZMod 2)) eq
    have pos : d≠0 := by obtain ⟨k,hk⟩ := odd; omega
    simp [zero,even,zero_pow pos] at cast
  · have zo := (Nat.even_or_odd z).resolve_left (fun ev ↦ even ev.natCast_zmod_two)
    have z1 : (z:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff' z 1 2).mpr (Nat.odd_iff.mp zo)
    have one : -(z:ZMod 2)=1 := by rw [z1]; decide
    simp [one,dz,zero] at sum

/-- The prime is assigned to d by evaluation at −z modulo that prime. -/
noncomputable def index (z r : ℕ) : ℕ :=
  if -(z:ZMod r)=1 then r else orderOf (-(z:ZMod r))

private theorem index_eq {z d r : ℕ} (dp : Nat.Prime d) (odd : Odd d)
    (rp : Nat.Prime r) (div : r∣quotient z d) : index z r=d := by
  let : Fact (Nat.Prime r) := ⟨rp⟩
  have sum := residue_sum r (z:=z) odd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr div] at sum
  unfold index
  split
  next one =>
    have zero : (d:ZMod r)=0 := by simpa [one] using sum.symm
    exact (Nat.prime_dvd_prime_iff_eq rp dp).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  next other =>
    have geom := geom_sum_mul (-(z:ZMod r)) d
    rw [←sum,zero_mul] at geom
    have pw : (-(z:ZMod r))^d=1 := sub_eq_zero.mp geom.symm
    exact ((Nat.dvd_prime dp).mp (orderOf_dvd_of_pow_eq_one pw)).resolve_left
      (fun eq ↦ other (orderOf_eq_one_iff.mp eq))

theorem witness {z d : ℕ} (zm : z%3=2) (dp : Nat.Prime d) (dm : d%3=2) (odd : Odd d) :
    ∃ r, Nat.Prime r ∧ r%3=2 ∧ r≠2 ∧ r∣quotient z d ∧ index z r=d ∧
      ((r=d ∧ d∣1+z) ∨ 2*d∣r-1) := by
  have zc : (z:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff' z 2 3).mpr zm
  have nz : -(z:ZMod 3)=1 := by rw [zc]; decide
  have qs : (quotient z d:ZMod 3)=(d:ZMod 3) := by simpa [nz] using residue_sum 3 (z:=z) odd
  have rem := (ZMod.natCast_eq_natCast_iff' _ _ 3).mp qs
  obtain ⟨r,rp,div,res⟩ := DensityModuli.prime_factor_two_mod_three (n:=quotient z d) (rem.trans dm)
  have nr : r≠2 := fun h ↦ no_two odd (h ▸ div)
  have idx := index_eq dp odd rp div
  refine ⟨r,rp,res,nr,div,idx,?_⟩
  let : Fact (Nat.Prime r) := ⟨rp⟩
  unfold index at idx
  split at idx
  next one =>
    left
    refine ⟨idx,?_⟩
    rw [←idx]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have eq : (z:ZMod r) = -1 := neg_eq_iff_eq_neg.mp one
    simp [eq]
  next other =>
    right
    have arg : -(z:ZMod r)≠0 := by
      intro zero
      rw [zero,orderOf_zero] at idx
      exact dp.ne_zero idx.symm
    have divd := ZMod.orderOf_dvd_card_sub_one arg
    rw [idx] at divd
    have rt := Nat.odd_iff.mp (rp.odd_of_ne_two nr)
    exact (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd (by omega) divd

end PrimeQuotients
#print axioms PrimeQuotients.witness
