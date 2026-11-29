import EvenFiveDivisors

/-! The full power of two dividing the exponent determines a modulus for every divisor. -/
namespace EvenFiveDivisors
open PrimeCoordinates

theorem divisor_congruence {n a b d s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (even : Even b) (layer : 2^s∣b) (div : d∣half b) : d ≡ 1 [MOD 3*2^(s+1)] := by
  have twelve := all_divisors h same even div
  have three : d ≡ 1 [MOD 3] := by change d%3=1; omega
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 3 2).pow_right _)).mp
  refine ⟨three,?_⟩
  have nz : d≠0 := by intro eq; rw [eq] at twelve; contradiction
  have prime_res (p : ℕ) (pp : p.Prime) (pd : p∣d) : p ≡ 1 [MOD 2^(s+1)] := by
    let _ : Fact p.Prime := ⟨pp⟩
    have rem := prime_residue h same even pp (pd.trans div)
    have p2 : p≠2 := by omega
    have neg : (-1:ZMod p)≠1 := by
      intro eq
      have two : (2:ZMod p)=0 := by linear_combination -eq
      exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using two)))
    obtain ⟨t,bt⟩ := layer
    let y : ZMod p := (5:ZMod p)^t
    have hv : 2*half b=1+5^b := by
      unfold half
      apply Nat.mul_div_cancel'
      have m := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=b)); omega
    have full := ((pd.trans div).trans (dvd_mul_left _ 2)).trans (dvd_of_eq hv)
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr full
    push_cast at zero
    have hit : y^(2^s) = -1 := by
      unfold y; rw [←pow_mul,Nat.mul_comm t _,←bt]
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using zero)
    have first : y^(2^s)≠1 := hit ▸ neg
    have last : y^(2^(s+1))=1 := by rw [pow_succ,pow_mul,hit]; norm_num
    have ord := orderOf_eq_prime_pow first last
    have yn : y≠0 := by intro z; rw [z,zero_pow (by positivity)] at last; exact zero_ne_one last
    exact ((Nat.modEq_iff_dvd' pp.one_lt.le).mpr (ord ▸ ZMod.orderOf_dvd_card_sub_one yn)).symm
  have fold (ls : List ℕ) (each : ∀ p∈ls, p ≡ 1 [MOD 2^(s+1)]) : ls.prod ≡ 1 [MOD 2^(s+1)] := by
    induction ls with
    | nil => rfl
    | cons p ps ih =>
      have l := each p (by simp)
      have r := ih (fun q hq ↦ each q (by simp [hq]))
      simpa only [List.prod_cons,mul_one] using l.mul r
  simpa only [Nat.prod_primeFactorsList nz] using fold d.primeFactorsList (fun _ mem ↦
    prime_res _ (Nat.prime_of_mem_primeFactorsList mem) (Nat.dvd_of_mem_primeFactorsList mem))

end EvenFiveDivisors
#print axioms EvenFiveDivisors.divisor_congruence
