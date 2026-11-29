import FinitePrimeCertificates
import AxisCollisionCertificates

/-! A checked residue and a collision on a divisor suffice to eliminate arbitrarily large odd multiples of a seed exponent. -/
namespace ModularFactorCertificates
open PrimeCoordinates CollisionSieve AxisCollisionCertificates FinitePrimeCertificates

theorem factor {z d q k : ℕ} (size : d<2^k) (eq : binaryPower k (z : ZMod q) d = -1) :
    q∣1+z^d := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [←binaryPower_eq k _ _ size,eq,add_neg_cancel]

theorem exclude {n a b z x d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (side : z=2 ∨ z=5) (coord : (if z=2 then a else b)=x) (dp : 0<d)
    (rem : x%(2*d)=d) (div : q∣1+z^d) (ps : List ℕ)
    (primes : primePath ps) (path : replay ps q 1=true) : False := by
  have rep : x=d*(2*(x/(2*d))+1) := by
    calc x = 2*d*(x/(2*d))+d := by simpa only [rem] using (Nat.div_add_mod x (2*d)).symm
         _ = _ := by ring
  have pos : 0<x := rep ▸ Nat.mul_pos dp (by omega)
  have odd : Odd (2*(x/(2*d))+1) := ⟨_,rfl⟩
  have ds := odd.nat_add_dvd_pow_add_pow (z^d) 1
  rw [one_pow,Nat.add_comm (z^d) 1,Nat.add_comm ((z^d)^_) 1,←pow_mul,←rep] at ds
  have shift := CollisionSieve.base_shift same side (coord ▸ pos)
  rw [coord] at shift
  exact CollisionSieve.excludes h same ((div.trans ds).trans shift) ps ((replay_eq ps primes _ _).trans path)

end ModularFactorCertificates
#print axioms ModularFactorCertificates.factor
#print axioms ModularFactorCertificates.exclude
