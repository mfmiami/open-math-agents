import PowerfulPartDensity

/-! An explicit complement formulation of the magnitude-ordered bound. -/

namespace PowerfulPartDensity
open Finset Filter PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

private theorem core_exponent (n p : ℕ) : (core n).factorization p≠1 := by
  have eq := factorization_ppart (repeated_sub n) p
  change (core n).factorization p=_ at eq
  by_cases mem : p∈repeated n
  · rw [eq,if_pos mem]; exact (mem_filter.mp mem).2
  · rw [eq,if_neg mem]; decide

theorem core_mem_values {n T : ℕ} (hn : n∈numbers T) : core n∈powerfulValues T := by
  obtain ⟨_,small,a,b,same⟩ := mem_numbers.mp hn
  have info (p : ℕ) := core_exponent n p
  have xa := info 2
  have yb := info 5
  rw [same,Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow] at xa yb
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : 2≠5),
    Finsupp.single_eq_of_ne (by decide : 5≠2),add_zero,zero_add] at xa yb
  exact mem_values.mpr ⟨small,a,b,xa,yb,same.symm⟩

theorem distinct_cores (T : ℕ) : ((numbers T).image core).card=(numbers T).card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have a := (CompletionInverse.solve_iff (core x) x).mpr ⟨(mem_numbers.mp hx).1,rfl⟩
  have b := (CompletionInverse.solve_iff (core x) y).mpr ⟨(mem_numbers.mp hy).1,eq.symm⟩
  exact Option.some.inj (a.symm.trans b)

def missing (T : ℕ) := powerfulValues T \ (numbers T).image core

theorem mem_missing {A T : ℕ} : A∈missing T ↔ A∈powerfulValues T ∧
    ¬∃ n, Erdos1052.IsUnitaryPerfect n ∧ core n=A := by
  constructor
  · intro hm
    obtain ⟨candidate,absent⟩ := Finset.mem_sdiff.mp hm
    refine ⟨candidate,?_⟩
    rintro ⟨n,h,same⟩
    obtain ⟨le,a,b,_,_,rep⟩ := mem_values.mp candidate
    have mem := mem_numbers.mpr ⟨h,same.le.trans le,a,b,same.trans rep.symm⟩
    exact absent (mem_image.mpr ⟨n,mem,same⟩)
  · rintro ⟨candidate,absent⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨candidate,?_⟩
    rintro mem
    obtain ⟨n,hn,eq⟩ := mem_image.mp mem
    exact absent ⟨n,(mem_numbers.mp hn).1,eq⟩

theorem exclusion_of_upper {c : ℝ} (bound : ∀ᶠ T in atTop, proportion T<c) :
    ∀ᶠ T : ℕ in atTop, 1-c < ((missing T).card:ℝ)/(powerfulValues T).card := by
  filter_upwards [bound,eventually_ge_atTop 1] with T small pos
  have sub : (numbers T).image core ⊆ powerfulValues T := by
    rintro A h; obtain ⟨n,hn,rfl⟩ := mem_image.mp h; exact core_mem_values hn
  have card := card_sdiff_add_card_eq_card sub
  change (missing T).card+((numbers T).image core).card=(powerfulValues T).card at card
  rw [distinct_cores] at card
  have sum : ((missing T).card:ℝ)+(numbers T).card=(powerfulValues T).card := by exact_mod_cast card
  have one : 1∈powerfulValues T := mem_values.mpr ⟨pos,0,0,by decide,by decide,by decide⟩
  have nz : (0:ℝ)<(powerfulValues T).card := by exact_mod_cast card_pos.mpr ⟨1,one⟩
  have less := (div_lt_iff₀ nz).mp small
  apply (lt_div_iff₀ nz).mpr
  linarith

theorem numerical_exclusion : ∀ᶠ T : ℕ in atTop,
    (99069670942/100000000000:ℝ) < ((missing T).card:ℝ)/(powerfulValues T).card := by
  convert exclusion_of_upper numerical_bound using 1
  norm_num

end PowerfulPartDensity
#print axioms PowerfulPartDensity.mem_missing
#print axioms PowerfulPartDensity.numerical_exclusion

#print axioms PowerfulPartDensity.exclusion_of_upper
