import SieveProfiles

/-!
# Counting exponents surviving a periodic sieve

Each row separates even exponents from odd exponents. The former are
halved, and the latter are counted by Euler's totient formula in whole
periods. No enumeration of the large common period is needed.
-/

namespace SieveProfiles

private theorem oddPass_even (m i : ℕ) : oddPass m (2*i)=false := by
  simp only [oddPass,decide_eq_false_iff_not]
  rintro ⟨_,cop⟩
  have dv := Nat.dvd_gcd (show 2∣2*m from dvd_mul_right _ _) (show 2∣2*i from dvd_mul_right _ _)
  rw [cop.gcd_eq_one] at dv
  omega

private theorem count_split (r : Row) (rs : List Row) (k : ℕ) :
    Nat.count (fun i ↦ passes (r::rs) i=true) (2*k) =
      Nat.count (fun i ↦ passes rs i=true) k + Nat.count (fun i ↦ oddPass (modulus r) i=true) (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [Nat.count_succ,ih]
    have ev : (2*k)%2=0 := by omega
    have od : (2*k+1)%2≠0 := by omega
    simp only [passes,if_pos ev,if_neg od,show 2*k/2=k by omega,oddPass_even,Bool.false_eq_true,
      if_false,add_zero]
    omega

private theorem count_coprime (m k : ℕ) :
    Nat.count (fun i ↦ m.Coprime i) (k*m)=k*Nat.totient m := by
  have one : Nat.count (fun i ↦ m.Coprime i) m=Nat.totient m := by
    rw [Nat.count_eq_card_filter_range]; rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.count_add,ih,Nat.succ_mul]
    simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_mul_right_add_right] using
      congrArg (k*Nat.totient m+·) one

def aligned : List Row → ℕ → Bool
  | [],_ => true
  | r::rs,L => decide (2∣L ∧ (modulus r=0 ∨ 2*modulus r∣L)) && phiCheck r && aligned rs (L/2)

def oddQuota (r : Row) (L : ℕ) := if modulus r=0 then 0 else (L/(2*modulus r))*phiWeight r

def quota : List Row → ℕ → ℕ
  | [],L => L
  | r::rs,L => quota rs (L/2)+oddQuota r L

private theorem count_congr (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (eq : ∀ i, P i ↔ Q i) (N : ℕ) : Nat.count P N=Nat.count Q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ,Nat.count_succ,ih]
    by_cases h : P N
    · rw [if_pos h,if_pos ((eq N).mp h)]
    · rw [if_neg h,if_neg (fun hq ↦ h ((eq N).mpr hq))]

private theorem count_odd (r : Row) (L j : ℕ) (ok : phiCheck r=true)
    (alignedRow : modulus r=0 ∨ 2*modulus r∣L) :
    Nat.count (fun i ↦ oddPass (modulus r) i=true) (j*L)=j*oddQuota r L := by
  by_cases z : modulus r=0
  · simp [z,oddPass,oddQuota,Nat.count]
  · obtain ⟨k,hk⟩ := alignedRow.resolve_left z
    have pos : 0<2*modulus r := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero z)
    rw [count_congr _ (fun i ↦ (2*modulus r).Coprime i) (by intro i; simp [oddPass,z]),oddQuota,if_neg z]
    rw [hk,show j*(2*modulus r*k)=(j*k)*(2*modulus r) by ring,count_coprime,phi_weight r z ok,
      Nat.mul_div_cancel_left k pos,Nat.mul_assoc]

theorem count_aligned (rs : List Row) (L j : ℕ) (ok : aligned rs L=true) :
    Nat.count (fun i ↦ passes rs i=true) (j*L)= j*quota rs L := by
  induction rs generalizing L with
  | nil => simp [passes,quota,Nat.count]
  | cons r rs ih =>
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨even,div⟩,pr⟩,tail⟩ := ok
    have split : j*L=2*(j*(L/2)) := by
      calc _=j*((L/2)*2) := by rw [Nat.div_mul_cancel even]
           _=_ := by ring
    rw [split,count_split,←split,ih _ tail,count_odd r L j pr div,quota,Nat.mul_add]

theorem count_period (rs : List Row) (L j : ℕ) (ok : aligned rs L=true) :
    Nat.count (fun i ↦ passes rs (j*L+i)=true) L=quota rs L := by
  have prev := count_aligned rs L j ok
  have next := count_aligned rs L (j+1) ok
  rw [Nat.succ_mul,Nat.count_add,prev,Nat.succ_mul] at next
  exact Nat.add_left_cancel next

def window (rs : List Row) (L j : ℕ) := (Finset.range L).filter (fun i ↦ passes rs (j*L+i)=true)

def oddWindow (r : Row) (L j : ℕ) := (Finset.range L).filter (fun i ↦ oddPass (modulus r) (j*L+i)=true)

theorem window_card (rs : List Row) (L j : ℕ) (ok : aligned rs L=true) :
    (window rs L j).card=quota rs L := (Nat.count_eq_card_filter_range _ _).symm.trans (count_period rs L j ok)

theorem oddWindow_card (r : Row) (rs : List Row) (L j : ℕ) (ok : aligned (r::rs) L=true) :
    (oddWindow r L j).card=oddQuota r L := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,div⟩,pr⟩,_⟩ := ok
  have p := count_odd r L j pr div
  have q := count_odd r L (j+1) pr div
  rw [Nat.succ_mul,Nat.count_add,p,Nat.succ_mul] at q
  exact (Nat.count_eq_card_filter_range _ _).symm.trans (Nat.add_left_cancel q)

theorem oddWindow_sub (r : Row) (rs : List Row) (L j : ℕ) : oddWindow r L j ⊆ window (r::rs) L j := by
  intro i hi
  obtain ⟨small,pass⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨small,?_⟩
  have odd := Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp (of_decide_eq_true pass).2).1
  simpa only [passes,if_neg (by have := Nat.odd_iff.mp odd; omega : ¬(j*L+i)%2=0)] using pass

end SieveProfiles
#print axioms SieveProfiles.count_period
