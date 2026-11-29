import CollisionSieve

/-!
# Odd exponents in a powerful part supported on 2 and 5

Only one factor of three is available in the full unitary divisor sum.
This requires any odd exponent of 2 or 5 to be 1 modulo 6, and the two
exponents cannot both be odd.
-/

namespace SieveParity
open Finset PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

private theorem exponent_two_five (a b : ℕ) :
    (2^a*5^b).factorization 2=a ∧ (2^a*5^b).factorization 5=b := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow]; simp

private theorem available {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    ¬9∣2*n := by
  intro d
  have sq : 3^2∣n := (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left d
  have coreDiv := CoreCongruences.square_dvd_core h.2.ne' Nat.prime_three sq
  have div : 3∣2^a*5^b := same ▸ (dvd_trans (by decide : 3∣3^2) coreDiv)
  rcases Nat.prime_three.dvd_mul.mp div with dl|dr
  · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dl)
  · exact (by decide : ¬3∣5) (Nat.prime_three.dvd_of_dvd_pow dr)

private theorem balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    sigma (core n)*(∏ p∈simple n,(1+p))=2*n := by
  calc
    _ = sigma n := by simpa only [Nat.add_comm 1,mul_comm (sigma (core n))] using split_sigma n
    _ = _ := prod_eq_two_mul h

theorem base_pair {a b : ℕ} (pa : 0<a) (pb : 0<b) :
    (1+2^a)*(1+5^b)∣sigma (2^a*5^b) := by
  let A := 2^a*5^b
  obtain ⟨two,five⟩ := exponent_two_five a b
  have hm2 : 2∈A.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; exact two ▸ pa.ne'
  have hm5 : 5∈A.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; exact five ▸ pb.ne'⟩
  change _∣sigma A
  rw [sigma,←Finset.mul_prod_erase A.primeFactors (fun p : ℕ ↦ 1+p^A.factorization p) hm2]
  rw [show A.factorization 2=a from two]
  apply Nat.mul_dvd_mul_left
  rw [←show A.factorization 5=b from five]
  exact Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^A.factorization p) hm5

theorem not_both_odd {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    ¬(Odd a ∧ Odd b) := by
  rintro ⟨oa,ob⟩
  have three := oa.nat_add_dvd_pow_add_pow 2 1
  have six := ob.nat_add_dvd_pow_add_pow 5 1
  rw [one_pow,Nat.add_comm (2^a) 1] at three
  rw [one_pow,Nat.add_comm (5^b) 1] at six
  have pair := base_pair (a:=a) (b:=b) (by obtain ⟨k,hk⟩ := oa; omega) (by obtain ⟨k,hk⟩ := ob; omega)
  rw [←same] at pair
  have d := (Nat.mul_dvd_mul three ((by decide : 3∣5+1).trans six)).trans pair
  exact available h same ((balance h) ▸ dvd_mul_of_dvd_left d _)

private theorem prime_two_mod_three {w : ℕ} (hw : w%3=2) :
    ∃ r, Nat.Prime r ∧ r∣w ∧ r%3=2 := by
  have prod_mod (l : List ℕ) (avoid : ∀ p∈l,p%3≠2) : l.prod%3≠2 := by
    induction l with
    | nil => decide
    | cons p ps ih =>
      have pmod := avoid p (by simp)
      have tail := ih (fun q hq ↦ avoid q (by simp [hq]))
      rw [List.prod_cons,Nat.mul_mod]
      rcases (show p%3=0 ∨ p%3=1 by omega) with h|h <;> simp [h]; omega
  by_contra! none
  have nw := prod_mod w.primeFactorsList (fun p hp ↦ none p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList (by omega : w≠0)] at nw; exact nw hw

private theorem double_three {n a b u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (seed : u∣sigma (core n)) (three : 3∣u)
    {w : ℕ} (wu : w∣u) (mod3 : w%3=2) (odd : ¬2∣w) (no5 : ¬5∣w) : False := by
  obtain ⟨p,pp,pw,pm⟩ := prime_two_mod_three mod3
  have p2 : ¬p∣2 := by
    intro d; exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d ▸ pw)
  have p5 : ¬p∣5 := by
    intro d; exact no5 ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp d ▸ pw)
  have pd : p∣2*n := (balance h) ▸ dvd_mul_of_dvd_left (pw.trans (wu.trans seed)) _
  have mem := Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_mul.mp pd).resolve_left p2,h.2.ne'⟩
  have outside : p∉repeated n := by
    intro inside
    have pf := primeFactors_ppart (repeated_sub n)
    have bad : p∣core n := Nat.dvd_of_mem_primeFactors (pf.symm ▸ inside)
    rw [same] at bad
    rcases pp.dvd_mul.mp bad with d|d
    · exact p2 (pp.dvd_of_dvd_pow d)
    · exact p5 (pp.dvd_of_dvd_pow d)
  have sm : p∈simple n := Finset.mem_sdiff.mpr ⟨mem,outside⟩
  have div := (show 3∣1+p by omega).trans (Finset.dvd_prod_of_mem (fun q : ℕ ↦ 1+q) sm)
  exact available h same ((balance h) ▸ Nat.mul_dvd_mul (three.trans seed) div)

private theorem cycle_residue {z m k r c : ℕ} (first : z^r ≡ c [MOD m])
    (step : z^k*c ≡ c [MOD m]) (t : ℕ) : z^(r+k*t) ≡ c [MOD m] := by
  induction t with
  | zero => simpa using first
  | succ t ih =>
    rw [show r+k*(t+1)=k+(r+k*t) by ring,pow_add]
    exact (ih.mul_left _).trans step


private theorem base_div {n a b z e : ℕ} (same : core n=2^a*5^b)
    (side : (z=2 ∧ e=a) ∨ (z=5 ∧ e=b)) (ep : 0<e) : 1+z^e∣sigma (core n) := by
  have exponent : (core n).factorization z=e := by
    rw [same]; rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (exponent_two_five _ _).1
    · exact (exponent_two_five _ _).2
  have mem : z∈(core n).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,exponent]; omega
  rw [←exponent]
  exact Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^(core n).factorization p) mem

/-- A divisor-sum factor already forces the residue condition at its own exponent. -/
theorem odd_seed_residue {n a b e z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (zcases : z=2 ∨ z=5) (sf : 1+z^e∣sigma (core n))
    (odd : Odd e) : e%6=1 := by
  have oa := Nat.odd_iff.mp odd
  by_contra ne
  have residues : e%12=3 ∨ e%12=5 ∨ e%12=9 ∨ e%12=11 := by omega
  rcases zcases with rfl|rfl <;> rcases residues with hr|hr|hr|hr
  · have congr := cycle_residue (z:=2) (k:=12) (r:=3) (m:=9) (c:=8) (by decide) (by decide) (e/12)
    rw [show 3+12*(e/12)=e by omega] at congr
    change 2^e%9=8 at congr
    have d : 9∣1+2^e := by omega
    exact available h same ((balance h) ▸ dvd_mul_of_dvd_left (d.trans sf) _)
  · have congr := cycle_residue (z:=2) (k:=12) (r:=5) (m:=90) (c:=32) (by decide) (by decide) (e/12)
    rw [show 5+12*(e/12)=e by omega] at congr
    change 2^e%90=32 at congr
    let w := 30*(2^e/90)+11
    have eq : 1+2^e=3*w := by dsimp [w]; omega
    apply double_three h same sf (by omega) (w:=w) (eq ▸ dvd_mul_left _ _)
    all_goals dsimp [w]; omega
  · have congr := cycle_residue (z:=2) (k:=12) (r:=9) (m:=9) (c:=8) (by decide) (by decide) (e/12)
    rw [show 9+12*(e/12)=e by omega] at congr
    change 2^e%9=8 at congr
    have d : 9∣1+2^e := by omega
    exact available h same ((balance h) ▸ dvd_mul_of_dvd_left (d.trans sf) _)
  · have congr := cycle_residue (z:=2) (k:=12) (r:=11) (m:=90) (c:=68) (by decide) (by decide) (e/12)
    rw [show 11+12*(e/12)=e by omega] at congr
    change 2^e%90=68 at congr
    let w := 30*(2^e/90)+23
    have eq : 1+2^e=3*w := by dsimp [w]; omega
    apply double_three h same sf (by omega) (w:=w) (eq ▸ dvd_mul_left _ _)
    all_goals dsimp [w]; omega
  · have congr := cycle_residue (z:=5) (k:=12) (r:=3) (m:=9) (c:=8) (by decide) (by decide) (e/12)
    rw [show 3+12*(e/12)=e by omega] at congr
    change 5^e%9=8 at congr
    have d : 9∣1+5^e := by omega
    exact available h same ((balance h) ▸ dvd_mul_of_dvd_left (d.trans sf) _)
  · have congr := cycle_residue (z:=5) (k:=12) (r:=5) (m:=180) (c:=65) (by decide) (by decide) (e/12)
    rw [show 5+12*(e/12)=e by omega] at congr
    change 5^e%180=65 at congr
    let w := 30*(5^e/180)+11
    have eq : 1+5^e=6*w := by dsimp [w]; omega
    apply double_three h same sf (by omega) (w:=w) (eq ▸ dvd_mul_left _ _)
    all_goals dsimp [w]; omega
  · have congr := cycle_residue (z:=5) (k:=12) (r:=9) (m:=9) (c:=8) (by decide) (by decide) (e/12)
    rw [show 9+12*(e/12)=e by omega] at congr
    change 5^e%9=8 at congr
    have d : 9∣1+5^e := by omega
    exact available h same ((balance h) ▸ dvd_mul_of_dvd_left (d.trans sf) _)
  · have congr := cycle_residue (z:=5) (k:=12) (r:=11) (m:=180) (c:=65) (by decide) (by decide) (e/12)
    rw [show 11+12*(e/12)=e by omega] at congr
    change 5^e%180=65 at congr
    let w := 30*(5^e/180)+11
    have eq : 1+5^e=6*w := by dsimp [w]; omega
    apply double_three h same sf (by omega) (w:=w) (eq ▸ dvd_mul_left _ _)
    all_goals dsimp [w]; omega

private theorem odd_residue {n a b e z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : (z=2 ∧ e=a) ∨ (z=5 ∧ e=b)) (odd : Odd e) : e%6=1 := by
  have pos : 0<e := by obtain ⟨k,hk⟩ := odd; omega
  exact odd_seed_residue h same (side.imp And.left And.left) (base_div same side pos) odd

/-- Every divisor of either odd exponent must be 1 modulo 6. -/
theorem odd_divisors {n a b e d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (side : e=a ∨ e=b) (odd : Odd e) (div : d∣e) : d%6=1 := by
  obtain ⟨x,dx⟩ := div
  have factors := Nat.odd_mul.mp (dx ▸ odd)
  have pos : 0<e := by obtain ⟨k,hk⟩ := odd; omega
  have seed (z : ℕ) (hz : (z=2 ∧ e=a) ∨ (z=5 ∧ e=b)) : 1+z^d∣sigma (core n) := by
    have full := base_div same hz pos
    have part := factors.2.nat_add_dvd_pow_add_pow (z^d) 1
    rw [one_pow,Nat.add_comm (z^d) 1,Nat.add_comm ((z^d)^x) 1,←pow_mul,←dx] at part
    exact part.trans full
  rcases side with ha|hb
  · exact odd_seed_residue h same (z:=2) (Or.inl rfl) (seed 2 (Or.inl ⟨rfl,ha⟩)) factors.1
  · exact odd_seed_residue h same (z:=5) (Or.inr rfl) (seed 5 (Or.inr ⟨rfl,hb⟩)) factors.1

theorem odd_exponents {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    (Odd a → a%6=1) ∧ (Odd b → b%6=1) :=
  ⟨odd_residue h same (Or.inl ⟨rfl,rfl⟩ : (2=2 ∧ a=a) ∨ (2=5 ∧ a=b)),
   odd_residue h same (Or.inr ⟨rfl,rfl⟩ : (5=2 ∧ b=a) ∨ (5=5 ∧ b=b))⟩

end SieveParity
#print axioms SieveParity.not_both_odd
#print axioms SieveParity.odd_exponents
#print axioms SieveParity.odd_divisors
