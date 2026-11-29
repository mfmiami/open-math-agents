import MixedObstructions

/-! Add certified rows to an existing profile. A conditional row at valuation one
uses a seed from the other coordinate when its exponent is an odd multiple of f. -/

namespace CoupledRows
open SieveProfiles CollisionSieve PrimeCoordinates

def extend : List Row → List Row → List Row
  | [],rs => rs
  | extra::es,[] => extra::es
  | extra::es,r::rs => (extra++r)::extend es rs

theorem extend_ok {z s : ℕ} (xs ys : List Row) (a : certified z s xs=true)
    (b : certified z s ys=true) : certified z s (extend xs ys)=true := by
  induction xs generalizing s ys with
  | nil => exact b
  | cons x xs ih =>
    cases ys with
    | nil => exact a
    | cons y ys =>
      simp only [certified,Bool.and_eq_true] at a b
      simp only [extend,certified,Bool.and_eq_true]
      refine ⟨?_,ih _ a.2 b.2⟩
      simpa only [testRow,List.all_append,Bool.and_eq_true] using And.intro a.1 b.1

def crossCheck (f : ℕ) (r : Row) : Bool := r.all (fun ⟨q,ps⟩ ↦
  CoreRows.checkPrime q && collision ps ((1+2^(2*q))*(1+5^f)) 1)

theorem modulus_append (xs ys : Row) : modulus (xs++ys)=modulus xs*modulus ys := by
  induction xs with
  | nil => simp [modulus]
  | cons x xs ih =>
    obtain ⟨q,ps⟩ := x
    simp only [List.cons_append,modulus,ih]
    split <;> simp [Nat.mul_assoc]

private theorem coprime_extra {n a b f : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (fp : 0<f) (rb : b%(2*f)=f) (ra : a%4=2) (xs : Row) (ok : crossCheck f xs=true) :
    modulus xs≠0 ∧ (modulus xs).Coprime (a/2) := by
  induction xs with
  | nil => simp [modulus]
  | cons x xs ih =>
    obtain ⟨q,ps⟩ := x
    simp only [crossCheck,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨⟨prime,cert⟩,rest⟩ := ok
    have qp := CoreRows.checkPrime_sound prime
    have forbid : ¬q∣a/2 := by
      rintro ⟨k,eq⟩
      have odd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
      obtain ⟨t,ht⟩ := (Nat.odd_mul.mp (eq ▸ odd)).2
      have form : a=t*(2*(2*q))+2*q := by
        calc a=2*(a/2) := by omega
             _=t*(2*(2*q))+2*q := by rw [eq,ht]; ring
      have rem : a%(2*(2*q))=2*q := by
        rw [form,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by have := qp.pos; omega)]
      exact MixedObstructions.collision_excludes h same (Nat.mul_pos (by decide) qp.pos) fp rem rb ps cert
    obtain ⟨nz,cp⟩ := ih rest
    rw [modulus,if_neg qp.ne_one]
    exact ⟨Nat.mul_ne_zero qp.ne_zero nz,(qp.coprime_iff_not_dvd.mpr forbid).mul_left cp⟩

def conditional (extra : Row) : List Row → List Row
  | r::s::rs => r::(extra++s)::rs
  | rs => rs

theorem conditional_pass {n a b f : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (fp : 0<f) (rb : b%(2*f)=f) (extra : Row) (checked : crossCheck f extra=true)
    (rows : List Row) (pass : passes rows a=true) : passes (conditional extra rows) a=true := by
  match rows with
  | [] => exact pass
  | [r] => exact pass
  | r::s::rs =>
    by_cases ea : a%2=0
    · by_cases half : (a/2)%2=0
      · simpa only [conditional,passes,if_pos ea,if_pos half] using pass
      · simp only [conditional,passes,if_pos ea,if_neg half] at pass ⊢
        obtain ⟨non,co⟩ := coprime_extra h same fp rb (by omega) extra checked
        obtain ⟨nz,cp⟩ := of_decide_eq_true pass
        apply decide_eq_true
        rw [modulus_append]
        exact ⟨Nat.mul_ne_zero non nz,by
          rw [show 2*(modulus extra*modulus s)=modulus extra*(2*modulus s) by ring]
          exact co.mul_left cp⟩
    · simpa only [conditional,passes,if_neg ea] using pass

end CoupledRows
#print axioms CoupledRows.conditional_pass
