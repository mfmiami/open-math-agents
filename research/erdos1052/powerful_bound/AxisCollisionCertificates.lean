import MixedObstructions
import CoupledTable
import OddExponentDensity

/-! Arithmetic-only replay for a path whose prime vertices have independent proofs. -/

namespace AxisCollisionCertificates
open SieveProfiles CollisionSieve PrimeCoordinates

def primePath : List ℕ → Prop
  | [] => True
  | p::ps => p.Prime ∧ primePath ps

def replay : List ℕ → ℕ → ℕ → Bool
  | [],_,_ => false
  | p::ps,u,seen => decide (¬p∣10 ∧ p∣u) &&
    (decide (p∣seen) || replay ps ((u/p)*(1+p)) (seen*p))

private theorem trial_complete {p : ℕ} (prime : p.Prime) (k d : ℕ) (lo : 2≤d) :
    CoreRows.trialBlock p k d=true := by
  induction k generalizing d with
  | zero =>
    apply decide_eq_true
    by_cases small : p < d*d
    · exact Or.inl small
    · right
      intro h
      rcases (Nat.dvd_prime prime).mp h with one|same
      · omega
      · subst d; nlinarith [prime.two_le]
  | succ k ih =>
    rw [CoreRows.trialBlock]
    split
    · rfl
    · rw [ih _ lo,ih _ (lo.trans (Nat.le_add_right d _))]; rfl

theorem check_complete {p : ℕ} (prime : p.Prime) : CoreRows.checkPrime p=true := by
  let k := p.log2/2+1
  have cap : p<2^(p.log2+1) := by simpa only [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have e : p.log2+1≤k+k := by dsimp [k]; omega
  have high := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) e)
  rw [pow_add] at high
  change (decide (2≤p ∧ p<(2+2^k)*(2+2^k)) && CoreRows.trialBlock p k 2)=true
  rw [trial_complete prime _ _ (by decide),Bool.and_true,decide_eq_true_eq]
  exact ⟨prime.two_le,by nlinarith only [high,Nat.zero_le (2^k)]⟩

theorem replay_eq (ps : List ℕ) (primes : primePath ps) (u seen : ℕ) :
    collision ps u seen=replay ps u seen := by
  induction ps generalizing u seen with
  | nil => rfl
  | cons p ps ih =>
    simp only [collision,replay,check_complete primes.1,Bool.true_and,ih primes.2]

abbrev Entry := ℕ × List ℕ
def Valid (z : ℕ) (r : Entry) := 0<r.1 ∧ collision r.2 (1+z^r.1) 1=true
def AllValid (z : ℕ) : List Entry → Prop
  | [] => True
  | r::rs => Valid z r ∧ AllValid z rs

theorem entry (z d : ℕ) (ps : List ℕ) (pos : 0<d) (primes : primePath ps)
    (ok : replay ps (1+z^d) 1=true) : Valid z (d,ps) :=
  ⟨pos,(replay_eq ps primes _ _).trans ok⟩

def avoids (rs : List Entry) (x : ℕ) := rs.all (fun r ↦ x%(2*r.1)!=r.1)

theorem avoids_sound {n a b z x : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (side : z=2 ∨ z=5) (coord : (if z=2 then a else b)=x) (rs : List Entry) (ok : AllValid z rs) :
    avoids rs x=true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨pos,yes⟩,rest⟩ := ok
    simp only [avoids,List.all_cons,Bool.and_eq_true,bne_iff_ne] at ih ⊢
    refine ⟨?_,ih rest⟩
    intro rem
    have eq := Nat.div_add_mod x (2*r.1)
    rw [rem] at eq
    have fact : (if z=2 then a else b)=r.1*(2*(x/(2*r.1))+1) := by
      calc _ = x := coord
           _ = 2*r.1*(x/(2*r.1))+r.1 := eq.symm
           _ = _ := by ring
    exact exclude_odd_multiple h same side pos fact r.2 yes

def passesAll (rs : List Row) (entries : List Entry) (x : ℕ) :=
  passes rs x && (x%2==0 || OddExponentDensity.allowed x) && avoids entries x

theorem passes_sound {n a b z x : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (side : z=2 ∨ z=5) (coord : (if z=2 then a else b)=x)
    (rs : List Row) (ok : certified z 1 rs=true) (es : List Entry) (extra : AllValid z es) :
    passesAll rs es x=true := by
  have pa := profiles_sound h same side rs (s:=1) (x:=x) (by decide) (by simpa using coord) ok
  have ax : x=a ∨ x=b := by rcases side with rfl|rfl <;> simp_all
  have odd : (x%2==0 || OddExponentDensity.allowed x)=true := by
    by_cases ev : x%2=0
    · simp [ev]
    · rw [OddExponentDensity.necessary h same ax (Nat.odd_iff.mpr (by omega)),Bool.or_true]
  simp only [passesAll,pa,odd,avoids_sound h same side coord es extra,Bool.and_true]

end AxisCollisionCertificates
#print axioms AxisCollisionCertificates.replay_eq
#print axioms AxisCollisionCertificates.passes_sound
