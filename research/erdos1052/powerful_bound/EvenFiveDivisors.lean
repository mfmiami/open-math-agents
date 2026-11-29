import SplitBinaryExponent
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! For an even exponent of five, the odd part of its shifted power is squarefree and every divisor is one modulo twelve. -/
namespace EvenFiveDivisors
open PrimeCoordinates AxisCollisionCertificates CollisionSieve

def half (b : ℕ) := (1+5^b)/2

private theorem residue {b : ℕ} (even : Even b) :
    half b%3=1 ∧ half b%2=1 ∧ 2*half b=1+5^b := by
  obtain ⟨t,ht⟩ := even
  have eq : b=2*t := by omega
  have mod : (5:ℕ)^b ≡ 1 [MOD 12] := by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show (5:ℕ)^2 ≡ 1 [MOD 12] by decide).pow t
  change 5^b%12=1 at mod
  unfold half; omega

private theorem outside {p b : ℕ} (bp : 0<b) (even : Even b) (pp : p.Prime) (div : p∣half b) : ¬p∣10 := by
  intro bad
  rcases pp.dvd_mul.mp (show p∣2*5 from bad) with two|five
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two
    have odd := (residue even).2.1; omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp five
    have d := div.trans (dvd_mul_left (half b) 2)
    rw [(residue even).2.2] at d
    have pow : 5∣5^b := dvd_pow_self _ (by omega)
    omega

theorem prime_residue {n a b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (even : Even b) (pp : p.Prime) (div : p∣half b) : p%12=1 := by
  by_cases bz : b=0
  · subst b; exact (pp.not_dvd_one (by simpa [half] using div)).elim
  have bp : 0<b := by omega
  obtain ⟨three,odd,double⟩ := residue even
  have out := outside bp even pp div
  have pOdd : p%2=1 := by
    have ne : p≠2 := by rintro rfl; exact out (by decide)
    exact Nat.odd_iff.mp (pp.odd_of_ne_two ne)
  have full := div.trans (dvd_mul_left (half b) 2)
  rw [double] at full
  let _ : Fact p.Prime := ⟨pp⟩
  have sq : ((5:ZMod p)^(b/2))^2 = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr full
    push_cast at z
    have eq : b/2*2=b := by obtain ⟨t,ht⟩ := even; omega
    rw [←pow_mul,eq]; exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using z)
  have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have m3 : p%3=1 := by
    by_contra fail
    obtain ⟨v,rep⟩ := div
    have red : (p%3*(v%3))%3=1 := by rwa [rep,Nat.mul_mod] at three
    have pm : p%3=2 := by
      by_cases z : p%3=0
      · simp [z] at red
      · omega
    have vm : v%3=2 := by rw [pm] at red; omega
    obtain ⟨q,qp,qv,qm⟩ := DensityModuli.prime_factor_two_mod_three vm
    have vo : v∣half b := rep ▸ dvd_mul_left _ _
    have qo := outside bp even qp (qv.trans vo)
    have prod : p*q∣half b := by rw [rep]; exact Nat.mul_dvd_mul_left p qv
    have trace := SplitBinaryExponent.twin pp qp out qo pm qm prod
    have shift := CollisionSieve.base_shift same (z:=5) (Or.inr rfl) (by simpa using bp)
    exact excludes h same (((dvd_mul_left (half b) 2).trans (dvd_of_eq double)).trans shift) _ trace
  omega

theorem all_divisors {n a b d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (even : Even b) (div : d∣half b) : d%12=1 := by
  have nz : d≠0 := by intro hz; subst d; have z := Nat.zero_dvd.mp div; have := (residue even).1; omega
  have all : ∀ p∈d.primeFactorsList, p%12=1 := fun p mem ↦
    prime_residue h same even (Nat.prime_of_mem_primeFactorsList mem) ((Nat.dvd_of_mem_primeFactorsList mem).trans div)
  have fold (ls : List ℕ) (each : ∀ p∈ls, p%12=1) : ls.prod%12=1 := by
    induction ls with
    | nil => decide
    | cons p ps ih =>
      have m := each p (by simp)
      have rest := ih (fun q hq ↦ each q (by simp [hq]))
      rw [List.prod_cons,Nat.mul_mod,m,rest]
  simpa only [Nat.prod_primeFactorsList nz] using fold d.primeFactorsList all

theorem no_prime_square {n a b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (even : Even b) (pp : p.Prime) : ¬p^2∣half b := by
  intro sq
  have div := (dvd_pow_self p (by decide : 2≠0)).trans sq
  by_cases bz : b=0
  · subst b; exact pp.not_dvd_one (by simpa [half] using div)
  have bp : 0<b := by omega
  have out := outside bp even pp div
  have ok : collision [p,p] (p*p) 1=true := by
    rw [replay_eq _ (show primePath [p,p] from ⟨pp,pp,trivial⟩)]
    simp [replay,out,Nat.mul_div_cancel_left _ pp.pos,pp.not_dvd_one]
  have ds := (dvd_mul_left (half b) 2).trans (dvd_of_eq (residue even).2.2)
  have shift := CollisionSieve.base_shift same (z:=5) (Or.inr rfl) (by simpa using bp)
  exact excludes h same ((by simpa only [pow_two] using sq : p*p∣half b).trans (ds.trans shift)) _ ok

end EvenFiveDivisors
#print axioms EvenFiveDivisors.prime_residue
#print axioms EvenFiveDivisors.all_divisors
#print axioms EvenFiveDivisors.no_prime_square
