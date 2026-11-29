import CollisionSieve

/-!
# Filtering exponents by their odd part

A row applies at one exact 2-adic valuation. An entry q excludes odd
quotients divisible by q. An entry 1 excludes the whole row. The stored
prime lists justify these exclusions using unitary divisor-sum collisions.
-/

namespace SieveProfiles
open PrimeCoordinates CollisionSieve
abbrev Row := List (ℕ × List ℕ)

def modulus : Row → ℕ
  | [] => 1
  | (q,_)::rs => if q=1 then 0 else q*modulus rs

def testRow (z s : ℕ) (r : Row) : Bool := r.all (fun ⟨q,ps⟩ ↦
  (q==1 || CoreRows.checkPrime q) && collision ps (1+z^(s*q)) 1)

def certified (z : ℕ) : ℕ → List Row → Bool
  | _,[] => true
  | s,r::rs => testRow z s r && certified z (2*s) rs

def oddPass (m x : ℕ) : Bool := decide (m≠0 ∧ (2*m).Coprime x)

def passes : List Row → ℕ → Bool
  | [],_ => true
  | r::rs,x => if x%2=0 then passes rs (x/2) else oddPass (modulus r) x

private theorem row_sound {n a b z s x : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : z=2 ∨ z=5) (sp : 0<s)
    (rep : (if z=2 then a else b)=s*x) (odd : Odd x) (r : Row) (ok : testRow z s r=true) :
    modulus r≠0 ∧ (modulus r).Coprime x := by
  induction r with
  | nil => simp [modulus]
  | cons item rest ih =>
    obtain ⟨q,ps⟩ := item
    simp only [testRow,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨prime,cert⟩,tail⟩ := ok
    have qpos : 0<q := prime.elim (fun eq ↦ eq ▸ Nat.zero_lt_one)
      (fun chk ↦ (CoreRows.checkPrime_sound chk).pos)
    have no : ¬q∣x := by
      rintro ⟨y,eq⟩
      obtain ⟨t,ht⟩ := (Nat.odd_mul.mp (eq ▸ odd)).2
      have fact : (if z=2 then a else b)=(s*q)*(2*t+1) := by rw [rep,eq,ht,Nat.mul_assoc]
      exact exclude_odd_multiple h same side (Nat.mul_pos sp qpos) fact ps cert
    have neq : q≠1 := fun eq ↦ no (eq ▸ one_dvd x)
    have pr := CoreRows.checkPrime_sound (prime.resolve_left neq)
    obtain ⟨nz,coprime⟩ := ih tail
    rw [modulus,if_neg neq]
    exact ⟨Nat.mul_ne_zero pr.ne_zero nz,(pr.coprime_iff_not_dvd.mpr no).mul_left coprime⟩

theorem profiles_sound {n a b z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : z=2 ∨ z=5) (rs : List Row) {s x : ℕ} (sp : 0<s)
    (rep : (if z=2 then a else b)=s*x) (ok : certified z s rs=true) : passes rs x=true := by
  induction rs generalizing s x with
  | nil => rfl
  | cons r rs ih =>
    simp only [certified,Bool.and_eq_true] at ok
    obtain ⟨row,tail⟩ := ok
    rw [passes]
    split
    next even =>
      apply ih (s:=2*s) (Nat.mul_pos (by decide) sp) _ tail
      rw [rep,show 2*s*(x/2)=s*((x/2)*2) by ring,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)]
    next odd =>
      have xo : Odd x := Nat.odd_iff.mpr (by omega)
      obtain ⟨nz,cop⟩ := row_sound h same side sp rep xo r row
      exact decide_eq_true ⟨nz,(Nat.coprime_two_left.mpr xo).mul_left cop⟩

def phiWeight : Row → ℕ
  | [] => 1
  | (q,_)::rs => (q-1)*phiWeight rs

def phiCheck : Row → Bool
  | [] => true
  | (q,_)::rs => if q=1 then true else CoreRows.checkPrime q && decide (q.Coprime (2*modulus rs)) && phiCheck rs

theorem phi_weight (r : Row) (nz : modulus r≠0) (ok : phiCheck r=true) :
    Nat.totient (2*modulus r)=phiWeight r := by
  induction r with
  | nil => decide
  | cons item rest ih =>
    obtain ⟨q,ps⟩ := item
    have neq : q≠1 := by rintro rfl; simp [modulus] at nz
    simp only [modulus,if_neg neq] at nz ⊢
    have rnz : modulus rest≠0 := by rintro eq; rw [eq,mul_zero] at nz; contradiction
    simp only [phiCheck,if_neg neq,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨check,cop⟩,tail⟩ := ok
    rw [show 2*(q*modulus rest)=q*(2*modulus rest) by ring,Nat.totient_mul cop,
      Nat.totient_prime (CoreRows.checkPrime_sound check),ih rnz tail,phiWeight]

end SieveProfiles
#print axioms SieveProfiles.profiles_sound
