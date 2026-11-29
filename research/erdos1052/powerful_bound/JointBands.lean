import ExponentDensity

/-! A sieve band selects exact 2-adic valuations from a certified axis profile.
Its terminal flag determines whether multiples of the final power of two survive. -/

namespace JointBands
open Finset Filter Topology SieveProfiles

def accepts (tail : Bool) : List Row → ℕ → Bool
  | [],_ => tail
  | r::rs,x => if x%2=0 then accepts tail rs (x/2) else oddPass (modulus r) x

def weight (tail : Bool) : List Row → ℕ → ℕ
  | [],L => if tail then L else 0
  | r::rs,L => weight tail rs (L/2) + oddQuota r L

private theorem split_count (tail : Bool) (r : Row) (rs : List Row) (k : ℕ) :
    Nat.count (fun i ↦ accepts tail (r::rs) i=true) (2*k) =
      Nat.count (fun i ↦ accepts tail rs i=true) k + Nat.count (fun i ↦ oddPass (modulus r) i=true) (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [Nat.count_succ,ih]
    have ev : (2*k)%2=0 := by omega
    have od : (2*k+1)%2≠0 := by omega
    simp only [accepts,if_pos ev,if_neg od,show 2*k/2=k by omega,oddPass_even,Bool.false_eq_true,
      if_false,add_zero]
    omega

theorem count_blocks (tail : Bool) (rs : List Row) (L j : ℕ) (alignedRows : aligned rs L=true) :
    Nat.count (fun i ↦ accepts tail rs i=true) (j*L) = j*weight tail rs L := by
  induction rs generalizing L with
  | nil => cases tail <;> simp [accepts,weight,Nat.count]
  | cons r rs ih =>
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at alignedRows
    obtain ⟨⟨⟨even,div⟩,phi⟩,rest⟩ := alignedRows
    have eq : j*L=2*(j*(L/2)) := by
      calc _=j*((L/2)*2) := by rw [Nat.div_mul_cancel even]
           _=_ := by ring
    rw [eq,split_count,←eq,ih _ rest,count_odd r L j phi div,weight,Nat.mul_add]

def layer : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => if x%2=0 then 1+layer k (x/2) else 0

def mask (pick : ℕ → Bool) : ℕ → List Row → List Row
  | _,[] => []
  | j,r::rs => (if pick j then r else ExponentDensity.blockedRow)::mask pick (j+1) rs

theorem selected (pick : ℕ → Bool) (rs : List Row) (j x : ℕ)
    (pass : passes rs x=true) (hit : pick (j+layer rs.length x)=true) :
    accepts (pick (j+rs.length)) (mask pick j rs) x=true := by
  induction rs generalizing j x with
  | nil => simpa [accepts,mask,layer] using hit
  | cons r rs ih =>
    by_cases ev : x%2=0
    · simp only [List.length_cons,layer,if_pos ev] at hit
      simp only [passes,if_pos ev] at pass
      simp only [mask,accepts,if_pos ev,List.length_cons]
      rw [show j+(rs.length+1)=j+1+rs.length by omega]
      apply ih _ _ pass
      simpa only [←Nat.add_assoc] using hit
    · simp only [List.length_cons,layer,if_neg ev,Nat.add_zero] at hit
      simpa only [mask,accepts,if_neg ev,hit,ite_true] using (show oddPass (modulus r) x=true by
        simpa only [passes,if_neg ev] using pass)

structure Band where
  rows : List Row
  tail : Bool

def bandFor (rs : List Row) (pick : ℕ → Bool) : Band := ⟨mask pick 0 rs,pick rs.length⟩

theorem bandFor_accepts (rs : List Row) (pick : ℕ → Bool) {x : ℕ}
    (pass : passes rs x=true) (sel : pick (layer rs.length x)=true) :
    accepts (bandFor rs pick).tail (bandFor rs pick).rows x=true := by
  simpa only [bandFor,Nat.zero_add] using selected pick rs 0 x pass (by simpa using sel)

def mass (s : Band) (L : ℕ) := weight s.tail s.rows L

end JointBands
#print axioms JointBands.count_blocks
#print axioms JointBands.bandFor_accepts
