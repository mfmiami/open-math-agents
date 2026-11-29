import AxisCollisionCertificates
import DensityModuli

/-! The two integer factors of 2^(2d)+1 force two demands for 3 whenever
d is 5 or 7 modulo 8 and is coprime to 5. -/

namespace SplitBinaryExponent
open AxisCollisionCertificates CollisionSieve PrimeCoordinates

def left (x : ℕ) := 2*x*(x-1)+1
def right (x : ℕ) := 2*x*(x+1)+1

private theorem factors (k : ℕ) : 1+2^(2*(2*k+1))=left (2^k)*right (2^k) := by
  let x := 2^k
  have p : 0<x := by dsimp [x]; positivity
  have eq : (x-1)+1=x := by omega
  have l : left x+2*x=2*x*x+1 := by
    calc _ = 2*x*((x-1)+1)+1 := by unfold left; ring
         _ = _ := by rw [eq]
  have bin : 2^(2*k+1)=2*x*x := by rw [pow_succ,two_mul,pow_add]; dsimp [x]; ring
  rw [show 2*(2*k+1)=(2*k+1)*2 by ring,pow_mul,bin]
  change 1+(2*x*x)^2=left x*right x
  unfold right
  nlinarith only [congrArg (fun v : ℕ ↦ v*(2*x*(x+1)+1)) l]

private def good (x : ℕ) := decide ((x%3=2 ∧ x%5≠0) ∨ (x%15=10 ∧ x%25≠0))

private theorem residue_table : (List.range 20).all (fun k ↦
    decide (¬(((2*k+1)%8=5 ∨ (2*k+1)%8=7) ∧ (2*k+1)%5≠0)) ||
      (good (left (2^k)%75) && good (right (2^k)%75)))=true := by decide +kernel

private theorem residue {k : ℕ} (bad : (2*k+1)%8=5 ∨ (2*k+1)%8=7) (five : ¬5∣2*k+1) :
    good (left (2^k)%75)=true ∧ good (right (2^k)%75)=true := by
  let j := k%20
  have same : 2^k ≡ 2^j [MOD 75] := by
    have base : 2^20 ≡ 1 [MOD 75] := by decide
    have h := (base.pow (k/20)).mul_right (2^j)
    rw [←pow_mul,←pow_add,one_pow,one_mul] at h
    simpa only [j,Nat.div_add_mod] using h
  have p : 0 < 2^k := by positivity
  have q : 0 < 2^j := by positivity
  have sub : 2^k-1 ≡ 2^j-1 [MOD 75] := by
    apply Nat.ModEq.add_left_cancel' 1
    simpa only [show 1+(2^k-1)=2^k by omega,show 1+(2^j-1)=2^j by omega] using same
  have leq : left (2^k) ≡ left (2^j) [MOD 75] := ((same.mul_left 2).mul sub).add_right 1
  have req : right (2^k) ≡ right (2^j) [MOD 75] := ((same.mul_left 2).mul (same.add_right 1)).add_right 1
  have info := List.all_eq_true.mp residue_table j (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at info
  have alt : (((2*j+1)%8=5 ∨ (2*j+1)%8=7) ∧ (2*j+1)%5≠0) := by dsimp [j]; omega
  rw [show left (2^k)%75=left (2^j)%75 from leq,show right (2^k)%75=right (2^j)%75 from req]
  exact info.resolve_left (fun h ↦ h alt)

private theorem forced_prime {v : ℕ} (ok : good (v%75)=true) (odd : ¬2∣v) :
    ∃ p, p.Prime ∧ p∣v ∧ ¬p∣10 ∧ p%3=2 := by
  have find {w : ℕ} (dv : w∣v) (mod3 : w%3=2) (five : ¬5∣w) :
      ∃ p, p.Prime ∧ p∣v ∧ ¬p∣10 ∧ p%3=2 := by
    obtain ⟨p,prime,div,res⟩ := DensityModuli.prime_factor_two_mod_three mod3
    refine ⟨p,prime,div.trans dv,?_,res⟩
    intro h
    rcases prime.dvd_mul.mp (show p∣2*5 from h) with h2|h5
    · exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h2 ▸ div.trans dv)
    · exact five ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 5)).mp h5 ▸ div)
  rcases of_decide_eq_true ok with h|h
  · exact find (dvd_refl v) (by omega) (by omega)
  · have five : 5∣v := by omega
    exact find (Nat.div_dvd_of_dvd five) (by omega) (by omega)

private theorem advance {p u seen : ℕ} {ps : List ℕ} (out : ¬p∣10) (div : p∣u)
    (next : replay ps ((u/p)*(1+p)) (seen*p)=true) : replay (p::ps) u seen=true := by
  simp [replay,out,div,next]

theorem twin {p q u : ℕ} (ps : p.Prime) (qs : q.Prime) (po : ¬p∣10) (qo : ¬q∣10)
    (pm : p%3=2) (qm : q%3=2) (pq : p*q∣u) :
    collision [p,q,3,3] u 1=true := by
  rw [replay_eq _ (show primePath [p,q,3,3] from ⟨ps,qs,by decide,by decide,trivial⟩)]
  obtain ⟨k,rfl⟩ := pq
  apply advance po (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ ps.pos]
  apply advance qo (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ qs.pos]
  let v := k*(1+p)*(1+q)
  have d : 3*3∣v := by
    change _∣k*(1+p)*(1+q)
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by omega : 3∣1+p) _) (by omega)
  obtain ⟨r,eq⟩ := d
  change replay [3,3] v _=true
  rw [eq]
  apply advance (by decide) (by exact dvd_mul_of_dvd_left (by decide : 3∣3*3) _)
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  simp [replay,Nat.mul_assoc]
  exact dvd_mul_of_dvd_right (dvd_mul_left 3 q) p

theorem forbidden_seed {d : ℕ} (bad : d%8=5 ∨ d%8=7) (five : ¬5∣d) :
    ∃ path, collision path (1+2^(2*d)) 1=true := by
  obtain ⟨k,rfl⟩ : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨gl,gr⟩ := residue bad five
  have odd (v : ℕ) : ¬2∣2*(2^k)*v+1 := by rw [Nat.mul_assoc]; omega
  obtain ⟨p,pp,pl,po,pm⟩ := forced_prime gl (odd _)
  obtain ⟨q,qp,qr,qo,qm⟩ := forced_prime gr (odd _)
  exact ⟨_,twin pp qp po qo pm qm ((factors k).symm ▸ Nat.mul_dvd_mul pl qr)⟩

/-- Every divisor of the odd half of the binary exponent that is coprime to five
has residue 1 or 3 modulo eight. -/
theorem divisor_condition {n a b d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (layer : a%4=2) (div : d∣a/2) (five : ¬5∣d) : d%8=1 ∨ d%8=3 := by
  obtain ⟨t,eq⟩ := div
  have odd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨od,ot⟩ := Nat.odd_mul.mp (eq ▸ odd)
  by_contra! fail
  have bad : d%8=5 ∨ d%8=7 := by have := Nat.odd_iff.mp od; omega
  obtain ⟨path,ok⟩ := forbidden_seed bad five
  obtain ⟨k,hk⟩ := ot
  have dp : 0<2*d := by omega
  have rep : a=(2*d)*(2*k+1) := by
    calc a=2*(a/2) := by omega
         _ = _ := by rw [eq,hk]; ring
  exact exclude_odd_multiple h same (z:=2) (Or.inl rfl) dp rep path ok

end SplitBinaryExponent
#print axioms SplitBinaryExponent.forbidden_seed
#print axioms SplitBinaryExponent.divisor_condition

#print axioms SplitBinaryExponent.twin
