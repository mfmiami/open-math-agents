import PeelingTheory

/-!
# Recovering a unitary perfect number from its powerful part

For an odd squarefree support S, write its unitary abundancy ratio as v/u.
Any prime in the reduced denominator must belong to S. Removing it permits
us to halve v, since both v and 1+p are even. The recursion therefore
terminates for every input. The final product test and powerful-part check
also reject invalid inputs. Only the project reductions and the lemmas in
PeelingTheory are used.
-/

namespace CompletionInverse
open Finset PrimeCoordinates

/-- Recover the product of the missing odd primes from the ratio v/u. -/
def recover (u v : ℕ) : Option ℕ :=
  if u=v then some 1 else if _h : v≤1 then none else
  let d := u/(u.gcd v)
  if d≤1 then none else
  let p := d.minFac
  if p=2 ∨ ¬2∣v then none else
  (recover ((u/p)*((1+p)/2)) (v/2)).map (p*·)
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem stripped {S : Finset ℕ} {p u v : ℕ} (mem : p∈S)
    (prime : Nat.Prime p) (du : p∣u) (dv : 2∣v) (even : 2∣1+p)
    (bal : u*(∏ q∈S,(1+q))=v*∏ q∈S,q) :
    ((u/p)*((1+p)/2))*(∏ q∈S.erase p,(1+q))=(v/2)*∏ q∈S.erase p,q := by
  rw [← Finset.mul_prod_erase S (fun q : ℕ ↦ 1+q) mem,
      ← Finset.mul_prod_erase S (fun q : ℕ ↦ q) mem] at bal
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos prime.pos (by decide : 0<2))
  calc
    _ = ((u/p)*p)*(((1+p)/2)*2)*(∏ q∈S.erase p,(1+q)) := by ring
    _ = v*(p*(∏ q∈S.erase p,q)) := by
      rw [Nat.div_mul_cancel du,Nat.div_mul_cancel even,mul_assoc]; exact bal
    _ = ((v/2)*2)*(p*(∏ q∈S.erase p,q)) := by rw [Nat.div_mul_cancel dv]
    _ = _ := by ring

private theorem forced {S : Finset ℕ} {u v : ℕ} (non : S.Nonempty) (pos : 0<u)
    (primes : ∀ p∈S, Nat.Prime p ∧ p≠2) (bal : u*(∏ q∈S,(1+q))=v*∏ q∈S,q) :
    let d := u/u.gcd v
    1<d ∧ d.minFac∈S ∧ d.minFac∣u ∧ 2∣v := by
  let d := u/u.gcd v
  let e := v/u.gcd v
  have red : d*(∏ q∈S,(1+q))=e*∏ q∈S,q := CoreRows.divide_balance pos bal
  have dpos : 0<d := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)
  have large : 1<d := by
    have div := OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator non primes red
    exact (primes _ (Finset.max'_mem S non)).1.one_lt.trans_le (Nat.le_of_dvd dpos div)
  let p := d.minFac
  have prime : Nat.Prime p := Nat.minFac_prime large.ne'
  have pd : p∣d := Nat.minFac_dvd _
  have cop : d.Coprime e := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ pos)
  have pe : ¬p∣e := by
    intro h
    exact prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd h)
  have dp : p∣∏ q∈S,q := (prime.dvd_mul.mp (red ▸ dvd_mul_of_dvd_left pd _)).resolve_left pe
  obtain ⟨q,hq,dq⟩ := (prime.prime.dvd_finsetProd_iff _).mp dp
  have mem : p∈S := (Nat.prime_dvd_prime_iff_eq prime (primes q hq).1).mp dq ▸ hq
  have du : p∣u := pd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have plus : 2∣1+p := by obtain ⟨j,hj⟩ := prime.odd_of_ne_two (primes _ mem).2; omega
  have tw : 2∣v*(∏ q∈S,q) := bal ▸ dvd_mul_of_dvd_right
    (plus.trans (Finset.dvd_prod_of_mem (fun q : ℕ ↦ 1+q) mem)) _
  have nod : ¬2∣∏ q∈S,q := by
    intro h
    obtain ⟨q,m,dq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    exact (primes _ m).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes _ m).1).mp dq).symm
  exact ⟨large,mem,du,(Nat.prime_two.dvd_mul.mp tw).resolve_right nod⟩

/-- Every odd squarefree support with the specified ratio is recovered exactly. -/
theorem recover_complete (S : Finset ℕ) {u v : ℕ} (pos : 0<u)
    (primes : ∀ p∈S, Nat.Prime p ∧ p≠2) (bal : u*(∏ q∈S,(1+q))=v*∏ q∈S,q) :
    recover u v=some (∏ q∈S,q) := by
  induction S using Finset.strongInduction generalizing u v with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|non
    · subst S; simp only [Finset.prod_empty,mul_one] at bal ⊢
      rw [recover,if_pos bal]
    · obtain ⟨large,mem,du,dv⟩ := forced non pos primes bal
      let p := (u/u.gcd v).minFac
      have pm : p∈S := mem
      have ⟨pr,odd⟩ := primes _ pm
      have even : 2∣1+p := by obtain ⟨j,hj⟩ := pr.odd_of_ne_two odd; omega
      have ne : u≠v := by
        intro eq
        subst v
        simp [Nat.div_self pos] at large
      have vpos : 0<v := by
        have h := Nat.mul_pos pos (Finset.prod_pos (s:=S) (f:=fun q : ℕ ↦ 1+q) (by intros;omega))
        rw [bal] at h; exact (Nat.pos_of_mul_pos_right h)
      have nextpos : 0<(u/p)*((1+p)/2) := Nat.mul_pos
        (Nat.div_pos (Nat.le_of_dvd pos du) pr.pos) (Nat.div_pos (by have := pr.two_le; omega) (by decide))
      have next := ih (S.erase p) (Finset.erase_ssubset pm) nextpos
        (fun q hq ↦ primes q (Finset.mem_of_mem_erase hq)) (stripped pm pr du dv even bal)
      rw [recover,if_neg ne,dif_neg (by omega : ¬v≤1),if_neg (by omega : ¬u/u.gcd v≤1)]
      change (if p=2 ∨ ¬2∣v then _ else _) = _
      rw [if_neg (not_or.mpr ⟨odd,not_not.mpr dv⟩),next]
      simp only [Option.map_some]
      rw [Finset.mul_prod_erase S (fun q : ℕ ↦ q) pm]

private theorem unitary_iff (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ↔ 0<n ∧ sigma n=2*n := by
  constructor
  · exact fun h ↦ ⟨h.2,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
  · rintro ⟨pos,eq⟩
    have sum := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne'
    change _ = sigma n at sum
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add pos.ne',eq] at sum
    exact ⟨by omega,pos⟩

private theorem support_data {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (even : 2∣core n) :
    (∀ p∈simple n, Nat.Prime p ∧ p≠2) ∧
    sigma (core n)*(∏ p∈simple n,(1+p))=(2*core n)*∏ p∈simple n,p := by
  constructor
  · intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors (simple_sub n hp), ?_⟩
    rintro rfl
    have nz : core n≠0 := OMA.R_Erdos1052_erdos_1052_R1.ppart_ne_zero (repeated_sub n)
    have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,nz⟩
    have pf := OMA.R_Erdos1052_erdos_1052_R1.primeFactors_ppart (repeated_sub n)
    exact (Finset.mem_sdiff.mp hp).2 (pf ▸ mem)
  · calc
      _ = sigma n := by simpa only [Nat.add_comm 1,mul_comm (sigma (core n))] using split_sigma n
      _ = 2*n := (unitary_iff n).mp unitary |>.2
      _ = _ := by rw [Nat.mul_assoc,Nat.mul_comm (core n),split_base unitary.2.ne']

private def candidate (A : ℕ) : Option ℕ :=
  if 32∣A then (recover (sigma A) (2*A)).map (A*·)
  else if A=1 then some 6 else if A=4 then some 60 else if A=9 then some 90 else none

private theorem candidate_complete {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    candidate (core n)=some n := by
  by_cases large : 32∣core n
  · obtain ⟨primes,bal⟩ := support_data h ((by decide : 2∣32).trans large)
    have pos : 0<sigma (core n) := Finset.prod_pos (fun _ _ ↦ by omega)
    rw [candidate,if_pos large,recover_complete (simple n) pos primes bal]
    simp only [Option.map_some]
    rw [Nat.mul_comm (core n),split_base h.2.ne']
  · have known := CoreRows.small_core (known:=[6,60,90]) large (by decide) (by decide) (by decide) h rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl|rfl|rfl
    · rw [show core 6=1 by decide +kernel]; decide +kernel
    · rw [show core 60=4 by decide +kernel]; decide +kernel
    · rw [show core 90=9 by decide +kernel]; decide +kernel

/-- A total decision procedure. The final validation uses the unitary divisor
product formula and checks that the proposed number has exactly the input core. -/
def solve (A : ℕ) : Option ℕ :=
  (candidate A).filter (fun n ↦ decide (0<n ∧ sigma n=2*n ∧ core n=A))

/-- The algorithm returns n if and only if n is unitary perfect with powerful part A. -/
theorem solve_iff (A n : ℕ) :
    solve A=some n ↔ Erdos1052.IsUnitaryPerfect n ∧ core n=A := by
  simp only [solve,Option.filter_eq_some_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,pos,eq,same⟩
    exact ⟨(unitary_iff n).mpr ⟨pos,eq⟩,same⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨pos,eq⟩ := (unitary_iff n).mp h
    exact ⟨candidate_complete h,pos,eq,rfl⟩

/-- A negative output rules out every integer with that powerful part. -/
theorem solve_none_iff (A : ℕ) :
    solve A=none ↔ ¬∃ n, Erdos1052.IsUnitaryPerfect n ∧ core n=A := by
  constructor
  · rintro failed ⟨n,h⟩
    have := (solve_iff A n).mpr h
    simp [failed] at this
  · intro absent
    cases out : solve A with
    | none => rfl
    | some n => exact (absent ⟨n,(solve_iff A n).mp out⟩).elim


private theorem ratio_order {S : Finset ℕ} {u v : ℕ}
    (primes : ∀ p∈S, Nat.Prime p ∧ p≠2) (bal : u*(∏ p∈S,(1+p))=v*∏ p∈S,p) :
    u≤v := by
  have pos : 0<∏ p∈S,p := Finset.prod_pos (fun p h ↦ (primes p h).1.pos)
  have le : (∏ p∈S,p)≤∏ p∈S,(1+p) :=
    Finset.prod_le_prod (by intros; omega) (by intros; omega)
  exact Nat.le_of_mul_le_mul_right (Nat.mul_le_mul_left u le |>.trans bal.le) pos

/-- With k missing odd primes, their shifted product fits under v^k with
the triangular power of two shown here. In particular 2^k divides v. -/
theorem numerator_budget (S : Finset ℕ) {u v : ℕ} (pos : 0<u)
    (primes : ∀ p∈S, Nat.Prime p ∧ p≠2) (bal : u*(∏ p∈S,(1+p))=v*∏ p∈S,p) :
    2^S.card∣v ∧ 2^(S.card.choose 2)*(∏ p∈S,(1+p))≤v^S.card := by
  induction S using Finset.strongInduction generalizing u v with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|non
    · subst S; simp
    · let T := S.erase (S.max' non)
      let p := S.max' non
      have mem : p∈S := Finset.max'_mem S non
      have ⟨pr,odd⟩ := primes p mem
      have du : p∣u := OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator non primes bal
      obtain ⟨large,_,_,dv⟩ := forced non pos primes bal
      have even : 2∣1+p := by obtain ⟨j,hj⟩ := pr.odd_of_ne_two odd; omega
      have nextpos : 0<(u/p)*((1+p)/2) := Nat.mul_pos
        (Nat.div_pos (Nat.le_of_dvd pos du) pr.pos) (Nat.div_pos (by have := pr.two_le; omega) (by decide))
      obtain ⟨div,bound⟩ := ih T (Finset.erase_ssubset mem) nextpos
        (fun q hq ↦ primes q (Finset.mem_of_mem_erase hq)) (stripped mem pr du dv even bal)
      have card : S.card=T.card+1 := by
        dsimp [T]; rw [Finset.card_erase_of_mem mem]
        have := Finset.card_pos.mpr non; omega
      have uv : u<v := lt_of_le_of_ne (ratio_order primes bal) (by
        rintro rfl; simp [Nat.div_self pos] at large)
      have pbound : 1+p≤v := by have := Nat.le_of_dvd pos du; omega
      have half : (v/2)*2=v := Nat.div_mul_cancel dv
      have exp : (T.card+1).choose 2=T.card+T.card.choose 2 := by
        simp only [Nat.choose_succ_succ',Nat.choose_one_right]
      constructor
      · rw [card,pow_succ,← half]
        exact Nat.mul_dvd_mul_right div 2
      · rw [card,exp,pow_add,←Finset.mul_prod_erase S (fun q : ℕ ↦ 1+q) mem]
        calc
          _ = (2^T.card*(1+p))*(2^(T.card.choose 2)*(∏ q∈T,(1+q))) := by dsimp [T,p]; ring
          _ ≤ (2^T.card*v)*(v/2)^T.card := Nat.mul_le_mul (Nat.mul_le_mul_left _ pbound) bound
          _ = ((v/2)*2)^T.card*v := by rw [mul_pow]; ring
          _ = v^(T.card+1) := by rw [half,pow_succ]

/-- Apply the bound using the reduced numerator of 2A/σ*(A), where A is
the powerful part. It bounds the whole number and the number of simple primes. -/
theorem size_from_powerful_part {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (even : 2∣core n) :
    let A := core n
    let v := (2*A)/((sigma A).gcd (2*A))
    let k := (simple n).card
    2^k∣v ∧ 2^(k.choose 2)*n≤A*v^k := by
  obtain ⟨primes,bal⟩ := support_data h even
  have pos : 0<sigma (core n) := Finset.prod_pos (fun _ _ ↦ by omega)
  have good := CoreRows.divide_balance pos bal
  have dpos := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ (2*core n)))
    (Nat.gcd_pos_of_pos_left (2*core n) pos)
  obtain ⟨div,est⟩ := numerator_budget (simple n) dpos primes good
  refine ⟨div,?_⟩
  have unshifted : (∏ p∈simple n,p)≤∏ p∈simple n,(1+p) :=
    Finset.prod_le_prod (by intros; omega) (by intros; omega)
  have lower := (Nat.mul_le_mul_left (2^((simple n).card.choose 2)) unshifted).trans est
  have answer := Nat.mul_le_mul_right (core n) lower
  rw [Nat.mul_assoc,split_base h.2.ne'] at answer
  exact answer.trans_eq (Nat.mul_comm _ _)


private theorem lift_budget {A n v k d : ℕ} (le : k≤d) (power : 2^d≤v)
    (bound : 2^(k.choose 2)*n≤A*v^k) : 2^(d.choose 2)*n≤A*v^d := by
  induction d, le using Nat.le_induction with
  | base => exact bound
  | succ j _ ih =>
    have step : 2^j≤v := (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)).trans power
    have previous := ih step
    have exp : (j+1).choose 2=j+j.choose 2 := by
      simp only [Nat.choose_succ_succ',Nat.choose_one_right]
    calc
      _ = 2^j*(2^(j.choose 2)*n) := by rw [exp,pow_add,Nat.mul_assoc]
      _ ≤ v*(A*v^j) := Nat.mul_le_mul step previous
      _ = A*v^(j+1) := by rw [pow_succ]; ring

/-- Apart from 6 and 90, the powerful part A alone supplies an explicit
upper bound for the whole number. Here d is the exponent of two in the
reduced numerator v of 2A/σ*(A). -/
theorem absolute_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let A := core n
    let v := (2*A)/((sigma A).gcd (2*A))
    let d := v.factorization 2
    n=6 ∨ n=90 ∨ 2^(d.choose 2)*n≤A*v^d := by
  by_cases even : 2∣core n
  · right; right
    let A := core n
    let g := (sigma A).gcd (2*A)
    let v := (2*A)/g
    have ap : A≠0 := OMA.R_Erdos1052_erdos_1052_R1.ppart_ne_zero (repeated_sub n)
    have twice : 0<2*A := by omega
    have vp : 0<v := Nat.div_pos (Nat.le_of_dvd twice (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ twice)
    obtain ⟨div,bound⟩ := size_from_powerful_part h even
    apply lift_budget (v:=v) ((Nat.prime_two.pow_dvd_iff_le_factorization vp.ne').mp div) _ bound
    exact Nat.le_of_dvd vp (Nat.ordProj_dvd v 2)
  · have small : ¬32∣core n := fun hd ↦ even ((by decide : 2∣32).trans hd)
    have mem := CoreRows.small_core (known:=[6,60,90]) small (by decide) (by decide) (by decide) h rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e
    · exact Or.inl e
    · subst n; exact (even (by decide +kernel)).elim
    · exact Or.inr (Or.inl e)

end CompletionInverse

#print axioms CompletionInverse.recover_complete
#print axioms CompletionInverse.solve_iff
#print axioms CompletionInverse.solve_none_iff

#print axioms CompletionInverse.numerator_budget
#print axioms CompletionInverse.size_from_powerful_part

#print axioms CompletionInverse.absolute_bound
