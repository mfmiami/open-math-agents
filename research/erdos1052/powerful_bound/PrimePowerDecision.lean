import PrimePowerBalance

/-! A checkable finite branching proof for a distinguished odd prime power. -/
namespace PrimePowerDecision
open Finset PrimePowerBalance

inductive Tree where
  | high
  | parity
  | clash (p : ℕ)
  | force (p : ℕ) (next : Tree)
  | branch (k m : ℕ) (choices : List (ℕ × Tree))

def top (u v p : ℕ) := u*(p+1)/Nat.gcd (u*(p+1)) (v*p)
def bottom (u v p : ℕ) := v*p/Nat.gcd (u*(p+1)) (v*p)

theorem remove {r b u v used p : ℕ} {S : Finset ℕ} (st : State r b u v used S) (mem : p∈S)
    (vp : 0 < v) : State r b (top u v p) (bottom u v p) (used*p) (S.erase p) := by
  let g := Nat.gcd (u*(p+1)) (v*p)
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos vp (st.primes p mem).pos)
  exact st.take mem gp (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

def needWith (test : ℕ → Bool) (r u v p : ℕ) := test p && decide (p∣u ∧ ¬p∣v ∧ ¬p∣r)

def checkWith (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | 0,_,_,_,_,_,_,_ => false
  | j+1,r,Y,u,v,used,lo,t =>
    let go (p lower : ℕ) (next : Tree) := checkWith test j r Y (top u v p) (bottom u v p) (used*p) lower next
    match t with
    | .high => decide (0 < v ∧ v≤u)
    | .parity => decide (¬2∣v)
    | .clash p => needWith test r u v p && decide (p∣used ∨ p < lo)
    | .force p next => decide (0 < v) && needWith test r u v p && go p lo next
    | .branch k m choices =>
      decide (0 < v ∧ ¬2^(k+2)∣v ∧ u*(Y+1)*(m+1)^k < v*Y*m^k) &&
      (List.range m).all (fun p ↦ !CoreRows.checkPrime p || decide (p∣2*r ∨ p∣used ∨ p < lo) ||
        (choices.map Prod.fst).contains p) &&
      choices.all (fun pair ↦ go pair.1 (pair.1+1) pair.2)

theorem soundWith {test : ℕ → Bool} (valid : ∀ {p}, test p=true → Nat.Prime p) {r b Y u v used fuel lo : ℕ} {S : Finset ℕ} {t : Tree} (st : State r b u v used S)
    (low : ∀ p∈S, lo≤p) (yb : Y≤r^b) (ok : checkWith test fuel r Y u v used lo t=true) : False := by
  induction fuel generalizing u v used S t lo with
  | zero => simp [checkWith] at ok
  | succ fuel ih =>
    have demanded (p : ℕ) (yes : needWith test r u v p=true) : p∈S := by
      simp only [needWith,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact st.demand (valid yes.1) yes.2.1 yes.2.2.1 yes.2.2.2
    cases t with
    | high =>
      simp only [checkWith,decide_eq_true_eq] at ok
      exact st.high ok.1 ok.2
    | parity =>
      simp only [checkWith,decide_eq_true_eq] at ok
      exact st.impossible_parity ok
    | clash p =>
      simp only [checkWith,Bool.and_eq_true,decide_eq_true_eq] at ok
      have mem := demanded p ok.1
      exact ok.2.elim (st.fresh p mem) (Nat.not_lt_of_ge (low p mem))
    | force p next =>
      simp only [checkWith,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ih (remove st (demanded p ok.1.2) ok.1.1) (fun q hq ↦ low q (mem_of_mem_erase hq)) ok.2
    | branch k m choices =>
      simp only [checkWith,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨x,xmem,xlt⟩ := st.small_prime yb ok.1.1.2.1 ok.1.1.2.2
      let p := S.min' ⟨x,xmem⟩
      have mem : p∈S := S.min'_mem _
      have least : ∀ q∈S,p≤q := fun q hq ↦ S.min'_le q hq
      have lt := (least x xmem).trans_lt xlt
      have test := List.all_eq_true.mp ok.1.2 p (List.mem_range.mpr lt)
      have clear' : ¬(p∣2*r ∨ p∣used ∨ p < lo) := not_or.mpr ⟨st.outside _ mem,
        not_or.mpr ⟨st.fresh _ mem,Nat.not_lt_of_ge (low _ mem)⟩⟩
      have covered : p∈choices.map Prod.fst := by
        simpa only [AxisCollisionCertificates.check_complete (st.primes _ mem),Bool.not_true,Bool.false_or,
          decide_eq_false clear',List.contains_iff_mem] using test
      obtain ⟨⟨q,child⟩,hit,eq⟩ := List.mem_map.mp covered
      change q=p at eq
      subst q
      apply ih (remove st mem ok.1.1.1) _ (List.all_eq_true.mp ok.2 (p,child) hit)
      intro q hq
      obtain ⟨different,before⟩ := mem_erase.mp hq
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (least q before) different.symm)

abbrev need := needWith CoreRows.checkPrime
abbrev check := checkWith CoreRows.checkPrime

theorem sound {r b Y u v used fuel lo : ℕ} {S : Finset ℕ} {t : Tree} (st : State r b u v used S)
    (low : ∀ p∈S, lo≤p) (yb : Y≤r^b) (ok : check fuel r Y u v used lo t=true) : False :=
  soundWith (fun h ↦ CoreRows.checkPrime_sound h) st low yb ok

/-- Membership in a list of certified primes handles the large forced factors. -/
def trialOrList (ps : List ℕ) (p : ℕ) : Bool :=
  if p≤20000 then CoreRows.checkPrime p else ps.contains p

theorem trialOrList_sound {ps : List ℕ} (good : AxisCollisionCertificates.primePath ps) {p : ℕ}
    (ok : trialOrList ps p=true) : Nat.Prime p := by
  have inList {qs : List ℕ} (valid : AxisCollisionCertificates.primePath qs) (mem : p∈qs) : Nat.Prime p := by
    induction qs with
    | nil => simp at mem
    | cons q qs ih =>
      rcases List.mem_cons.mp mem with eq|rest
      · exact eq ▸ valid.1
      · exact ih valid.2 rest
  unfold trialOrList at ok
  split at ok
  · exact CoreRows.checkPrime_sound ok
  · exact inList good (List.contains_iff_mem.mp ok)

end PrimePowerDecision
#print axioms PrimePowerDecision.remove
#print axioms PrimePowerDecision.sound
#print axioms PrimePowerDecision.soundWith
#print axioms PrimePowerDecision.trialOrList_sound
