import SieveParity
import SieveTable

/-!
# Cross restrictions between two even exponents

The product of one divisor-sum factor from each side can demand the same
prime twice even when neither side alone does. Each entry applies to odd
multiples of the displayed seed exponents in both coordinates.
-/

namespace MixedObstructions
open PrimeCoordinates CollisionSieve SieveProfiles

private theorem seed {z d x : ℕ} : 1+z^d∣1+z^(d*(2*x+1)) := by
  have odd : Odd (2*x+1) := ⟨x,rfl⟩
  have part := odd.nat_add_dvd_pow_add_pow (z^d) 1
  simpa only [one_pow,Nat.add_comm (z^d) 1,Nat.add_comm ((z^d)^(2*x+1)) 1,pow_mul] using part

theorem collision_excludes {n a b d f : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (dp : 0 < d) (fp : 0 < f)
    (ra : a%(2*d)=d) (rb : b%(2*f)=f) (trace : List ℕ)
    (ok : collision trace ((1+2^d)*(1+5^f)) 1=true) : False := by
  have factor (x s : ℕ) (rem : x%(2*s)=s) : x=s*(2*(x/(2*s))+1) := by
    have eq := Nat.div_add_mod x (2*s)
    rw [rem] at eq
    calc x = 2*s*(x/(2*s))+s := eq.symm
         _ = _ := by ring
  have da := factor a d ra
  have db := factor b f rb
  have ap : 0 < a := da ▸ Nat.mul_pos dp (by omega)
  have bp : 0 < b := db ▸ Nat.mul_pos fp (by omega)
  have factors := SieveParity.base_pair ap bp
  have ad : 1+2^d∣1+2^a := by
    rw [da]
    exact seed
  have bd : 1+5^f∣1+5^b := by
    rw [db]
    exact seed
  exact excludes h same ((Nat.mul_dvd_mul ad bd).trans (same ▸ factors)) trace ok

abbrev Rule := ℕ × ℕ × List ℕ

def rules : List Rule := [
  (6,2,[13,13]), (10,2,[13,7,41,7]), (22,2,[13,7,2113,7]), (398,2,[13,7,797,7]),
  (6,64,[13,7,769,7]), (10,64,[41,7,769,7]), (22,64,[769,7,2113,7]),
  (142,64,[569,3,769,11,3]), (398,64,[769,7,797,7]), (454,64,[769,11,5449,109,11]),
  (458,64,[769,11,2749,11])]

def valid (r : Rule) : Bool :=
  decide (0 < r.1 ∧ 0 < r.2.1) && collision r.2.2 ((1+2^r.1)*(1+5^r.2.1)) 1

def forbidden (a b : ℕ) := rules.any (fun r ↦ a%(2*r.1)==r.1 && b%(2*r.2.1)==r.2.1)

private theorem checked : rules.all valid=true := by decide +kernel

/-- Every seed pair passed both earlier single-coordinate profiles. -/
theorem new_seeds : rules.all (fun r ↦ passes SieveTable.two r.1 && passes SieveTable.five r.2.1)=true := by
  decide +kernel

theorem excluded {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) : forbidden a b=false := by
  by_contra! yes
  have yes' : forbidden a b=true := by cases eq : forbidden a b <;> simp_all
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp yes'
  have cert := List.all_eq_true.mp checked r mem
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at cert
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  exact collision_excludes h same cert.1.1 cert.1.2 hit.1 hit.2 r.2.2 cert.2

end MixedObstructions
#print axioms MixedObstructions.new_seeds
#print axioms MixedObstructions.excluded
