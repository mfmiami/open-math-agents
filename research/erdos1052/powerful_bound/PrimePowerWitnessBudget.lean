import ThreeAdicWitnessBudget

/-!
# Counting prime-power divisors of the binary exponent with multiplicity

For odd a, each power q^j dividing a, with q prime and q = 5 modulo 6 and
j positive, forces a distinct prime r = 5 modulo 6 in 2^a + 1. Its identifying
invariant is the multiplicative order of -2 modulo r. Counting these primes in
the unitary divisor sum gives a lower bound on the exponent of 3 in n.

For an arbitrary source b congruent to 2 modulo 3, primes q dividing b+1
contribute one witness each. The other eligible primes contribute one witness
for each power appearing in the exponent of b.
-/
namespace PrimePowerWitnessBudget
open Finset ExponentWitnesses ThreeAdicWitnessBudget
open OMA.R_Erdos1052_erdos_1052_R1

def weight (a : ℕ) : ℕ := ∑ q ∈ badDivisors a, a.factorization q

/-- One prime for each power, with no ambiguity between powers of the same prime. -/
theorem layer_away {b q : ℕ} (base : b % 3 = 2) (hq : q.Prime) (res : q % 6 = 5)
    (away : ¬q ∣ b+1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r % 6 = 5 ∧ r ∣ b^(q^(j+1))+1 ∧
      orderOf (-(b : ZMod r)) = q^(j+1) ∧ 2*q^(j+1) ∣ r-1 := by
  have oq := hq.odd_of_ne_two (by omega)
  have oe := oq.pow (n:=j)
  let z := b^(q^j)
  have zm : z % 3 = 2 := by
    have bc : (b : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff' b 2 3).mpr base
    have minus : (b : ZMod 3) = -1 := bc.trans (by decide)
    apply (ZMod.natCast_eq_natCast_iff' z 2 3).mp
    change ((b^(q^j) : ℕ) : ZMod 3) = 2
    push_cast
    rw [minus,oe.neg_one_pow]; decide
  obtain ⟨r,hr,rm,nr,dv,idx,_⟩ := PrimeQuotients.witness zm hq (by omega) oq
  have rr := Nat.odd_iff.mp (hr.odd_of_ne_two nr)
  have root : r ∣ b^(q^(j+1))+1 := by
    have part := dv.trans (dvd_mul_right (PrimeQuotients.quotient z q) (1+z))
    rw [PrimeQuotients.equation oq] at part
    simpa only [z,pow_succ q j,pow_mul,Nat.add_comm 1] using part
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have form : (-(b : ZMod r))^(q^j) = -(z : ZMod r) := by
    simp only [z,Nat.cast_pow,oe.neg_pow]
  have no : -(z : ZMod r) ≠ 1 := by
    intro one
    have same : r=q := by simpa [PrimeQuotients.index,one] using idx
    subst r
    have eq : -(b : ZMod q)=1 := by
      simpa only [z,Nat.cast_pow,ZMod.pow_card_pow] using one
    apply away
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -eq
  have suborder : orderOf (-(z : ZMod r)) = q := by simpa [PrimeQuotients.index,no] using idx
  have ord : orderOf (-(b : ZMod r)) = q^(j+1) := by
    apply orderOf_eq_prime_pow (p:=q) (n:=j)
    · rwa [form]
    · rw [pow_succ q j,pow_mul,form,← suborder,pow_orderOf_eq_one]
  have nz : (-(b : ZMod r)) ≠ 0 := by
    intro zero
    rw [zero,orderOf_zero] at ord
    exact (pow_ne_zero _ hq.ne_zero) ord.symm
  have bound := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at bound
  exact ⟨r,hr,by omega,root,ord,
    (Nat.coprime_two_left.mpr (oq.pow)).mul_dvd_of_dvd_of_dvd (by omega) bound⟩

theorem layer {q : ℕ} (hq : q.Prime) (res : q % 6 = 5) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r % 6 = 5 ∧ r ∣ 2^(q^(j+1))+1 ∧
      orderOf (-2 : ZMod r) = q^(j+1) ∧ 2*q^(j+1) ∣ r-1 := by
  have away : ¬ q ∣ 2+1 := fun d ↦ by have := Nat.le_of_dvd (by decide : 0<2+1) d; omega
  simpa only [Nat.cast_ofNat] using layer_away (b:=2) (by decide) hq res away j

/-- Factors of b+1 may supply a nonprimitive witness. Count each such prime once,
and count every occurrence of the remaining primes congruent to 5 modulo 6. -/
def sourceWeight (b e : ℕ) : ℕ :=
  ∑ q ∈ badDivisors e, if q ∣ b+1 then 1 else e.factorization q

private def layers (b e : ℕ) : Finset ((_:ℕ) × ℕ) :=
  (badDivisors e).sigma (fun q ↦ range (if q ∣ b+1 then 1 else e.factorization q))

private theorem card_layers (b e : ℕ) : (layers b e).card = sourceWeight b e := by
  simp [layers,sourceWeight,Finset.card_sigma]

private theorem source_count {n b : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (base : b % 3 = 2) (odd : Odd (n.factorization b)) :
    sourceWeight b (n.factorization b) ≤ (witnesses n b).card + (oddSources n b).card := by
  classical
  let a := n.factorization b
  have an : a ≠ 0 := odd.pos.ne'
  have source : b ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact an
  have term : 1+b^a ∣ 2*n := (Finset.dvd_prod_of_mem
    (fun p : ℕ ↦ 1+p^n.factorization p) source).trans (dvd_of_eq (prod_eq_two_mul perfect))
  let T := (witnesses n b) ∪ (oddSources n b)
  have put {r : ℕ} (rn : r ∈ n.primeFactors) (ne : r ≠ b) (res : r % 6 = 5) : r ∈ T := by
    rcases Nat.even_or_odd (n.factorization r) with ev|od
    · exact mem_union_left _ (mem_filter.mpr ⟨rn,ne,res,ev⟩ : r ∈ witnesses n b)
    · exact mem_union_right _ (mem_filter.mpr ⟨rn,ne,res,od⟩ : r ∈ oddSources n b)
  have pick : ∀ x ∈ layers b a, ∃ r ∈ T, PrimeQuotients.index b r = x.1^(x.2+1) := by
    intro ⟨q,j⟩ mem
    obtain ⟨inQ,inJ⟩ := mem_sigma.mp mem
    obtain ⟨pf,res⟩ := mem_filter.mp inQ
    have hq := Nat.prime_of_mem_primeFactors pf
    have jlt := mem_range.mp inJ
    by_cases old : q ∣ b+1
    · simp only [if_pos old] at jlt
      have zero : j = 0 := by omega
      obtain ⟨r,rn,ne,rm,idx,_,_⟩ := ExponentWitnesses.candidate perfect base odd inQ
      exact ⟨r,put rn ne rm,by simpa [zero] using idx⟩
    · simp only [if_neg old] at jlt
      have d := (hq.pow_dvd_iff_le_factorization an).mpr (Nat.succ_le_of_lt jlt)
      obtain ⟨r,hr,rm,root,order,_⟩ := layer_away base hq res old j
      obtain ⟨m,hm⟩ := d
      have om : Odd m := (Nat.odd_mul.mp (hm ▸ odd : Odd (q^(j+1)*m))).2
      have shifts : b^(q^(j+1))+1 ∣ b^a+1 := by
        rw [hm,pow_mul]
        simpa only [one_pow] using om.nat_add_dvd_pow_add_pow (b^(q^(j+1))) 1
      have rshift : r ∣ 1+b^a := by simpa only [Nat.add_comm 1] using root.trans shifts
      have rn := (hr.dvd_mul.mp (rshift.trans term)).resolve_left
        (fun dv ↦ (show r ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp dv))
      have ne : r ≠ b := by
        rintro rfl
        exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self r an)).mpr rshift)
      have nontrivial : -(b : ZMod r) ≠ 1 := by
        intro one
        have big : 1 < q^(j+1) := one_lt_pow' hq.one_lt (Nat.succ_ne_zero j)
        rw [one,orderOf_one] at order
        exact big.ne order
      refine ⟨r,put (Nat.mem_primeFactors.mpr ⟨hr,rn,perfect.2.ne'⟩) ne rm,?_⟩
      simpa [PrimeQuotients.index,nontrivial] using order
  choose! f mem ord using pick
  have count := Finset.card_le_card_of_injOn f (s:=layers b a) (t:=T) mem (by
    intro x hx y hy eq
    have xe := ord x hx
    have ye := ord y hy
    rw [eq] at xe
    have px := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hx).1).1
    have py := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_sigma.mp hy).1).1
    obtain ⟨bases,indices⟩ := px.pow_inj py (xe.symm.trans ye)
    exact Sigma.ext bases (by cases x; cases y; cases bases; simpa using indices))
  rw [card_layers] at count
  exact count.trans (card_union_le _ _)

/-- Every prime with an odd exponent and residue 2 modulo 3 supplies its full
3-adic contribution, including that of the exponent. -/
theorem valuation_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 =
      ∑ p ∈ n.primeFactors.filter (fun p ↦ p % 3 = 2 ∧ Odd (n.factorization p)),
        ((p+1).factorization 3 + (n.factorization p).factorization 3) := by
  classical
  have amount (p e : ℕ) :
      (1+p^e).factorization 3 =
        if p % 3 = 2 ∧ Odd e then (p+1).factorization 3 + e.factorization 3 else 0 := by
    split_ifs with yes
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨res,oe⟩ := yes
      simp only [Nat.factorization_def _ Nat.prime_three]
      simpa only [one_pow,Nat.add_comm 1] using
        (padicValNat.pow_add_pow (p:=3) (x:=p) (y:=1) (by decide : Odd 3)
          (by omega) (by omega) oe)
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro divides
      have eq := (ZMod.natCast_eq_zero_iff _ 3).mpr divides
      push_cast at eq
      rcases Nat.even_or_odd e with ⟨t,ht⟩ | oe
      · have sq : ∀ x : ZMod 3, 1+x*x ≠ 0 := by decide
        rw [ht,pow_add] at eq
        exact sq _ eq
      · have pos := oe.pos
        have res : p % 3 ≠ 2 := fun two ↦ yes ⟨two,oe⟩
        have alternatives : p % 3 = 0 ∨ p % 3 = 1 := by omega
        rcases alternatives with zero|one
        · have z : (p : ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
              (Nat.dvd_of_mod_eq_zero zero)
          simp [z,zero_pow pos.ne'] at eq
        · have o : (p : ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff' p 1 3).mpr one
          rw [o,one_pow] at eq
          exact (by decide : (1 : ZMod 3)+1 ≠ 0) eq
  have balance := congrArg (fun x : ℕ ↦ x.factorization 3) (prod_eq_two_mul perfect)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 3 =
    (2*n).factorization 3 at balance
  rw [Nat.factorization_prod_apply (fun p hp ↦ by positivity),
    Nat.factorization_mul (by decide) perfect.2.ne',Finsupp.add_apply] at balance
  have two : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [two,zero_add] at balance
  simpa only [Finset.sum_filter,amount] using balance.symm

private theorem capacity {n b : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (base : b % 3 = 2) (odd : Odd (n.factorization b)) :
    (b+1).factorization 3 + (n.factorization b).factorization 3 + (oddSources n b).card ≤ n.factorization 3 := by
  let f := fun p : ℕ ↦ (p+1).factorization 3 + (n.factorization p).factorization 3
  let S := n.primeFactors.filter (fun p ↦ p % 3 = 2 ∧ Odd (n.factorization p))
  have src : b ∈ S := by
    apply mem_filter.mpr
    refine ⟨?_,base,odd⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact odd.pos.ne'
  have sub : oddSources n b ⊆ S.erase b := by
    intro p hp
    obtain ⟨mem,ne,res,od⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem,by omega,od⟩⟩
  have count : (oddSources n b).card ≤ ∑ p ∈ S.erase b, f p := by
    calc
      _ = ∑ _p ∈ oddSources n b, 1 := by simp
      _ ≤ ∑ p ∈ oddSources n b, f p := by
        apply sum_le_sum
        intro p hp
        have res := (mem_filter.mp hp).2.2.1
        have val := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (by omega : 3∣p+1)
        dsimp [f]; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset sub
  rw [valuation_balance perfect]
  change _ ≤ ∑ p ∈ S, f p
  rw [← Finset.add_sum_erase S f src]
  exact Nat.add_le_add_left count (f b)

/-- A pointwise bound for any source prime congruent to 2 modulo 3 that occurs
to an odd exponent. -/
theorem source_budget {n b : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (base : b % 3 = 2) (odd : Odd (n.factorization b)) :
    sourceWeight b (n.factorization b) + (b+1).factorization 3 + (n.factorization b).factorization 3 ≤
      (witnesses n b).card + n.factorization 3 := by
  have count := source_count perfect base odd
  have cap := capacity perfect base odd
  omega

private theorem weight_two (e : ℕ) : sourceWeight 2 e = weight e := by
  apply Finset.sum_congr rfl
  intro q mem
  have res := (mem_filter.mp mem).2
  have away : ¬ q ∣ 2+1 := fun d ↦ by have := Nat.le_of_dvd (by decide : 0<2+1) d; omega
  simp [away]

/-- Repetitions of a prime in the binary exponent each consume one place in the bound. -/
theorem budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 2)) :
    weight (n.factorization 2) + 1 + (n.factorization 2).factorization 3 ≤
      (witnesses n 2).card + n.factorization 3 := by
  have one : (2+1 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  simpa only [weight_two,one] using source_budget perfect (by decide : 2 % 3 = 2) odd

private theorem repeated_witness (n b : ℕ) : witnesses n b ⊆ (PrimeCoordinates.repeated n).erase 2 := by
  intro p hp
  obtain ⟨pf,_,res,⟨j,hj⟩⟩ := mem_filter.mp hp
  exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨pf,by omega⟩⟩

/-- Once the count forces 3 itself to repeat, it consumes one of the K places
available for repeated odd primes and cannot be one of the witnesses. -/
theorem bounded_repetitions {n K : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (few : ((PrimeCoordinates.repeated n).erase 2).card ≤ K)
    (many : K < weight (n.factorization 2)) :
    9 ∣ n ∧ weight (n.factorization 2) + 2 + (n.factorization 2).factorization 3 ≤
      K + n.factorization 3 := by
  have bound := budget perfect odd
  have sub := repeated_witness n 2
  have crude := card_le_card sub
  have high : 2 ≤ n.factorization 3 := by omega
  have three : 3 ∈ n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have rep : 3 ∈ (PrimeCoordinates.repeated n).erase 2 :=
    mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨three,by omega⟩⟩
  have avoid : witnesses n 2 ⊆ ((PrimeCoordinates.repeated n).erase 2).erase 3 := by
    intro p mem
    have res := (mem_filter.mp mem).2.2.1
    exact mem_erase.mpr ⟨by omega,sub mem⟩
  have card := card_le_card avoid
  rw [card_erase_of_mem rep] at card
  have pos := card_pos.mpr ⟨3,rep⟩
  exact ⟨(Nat.prime_three.pow_dvd_iff_le_factorization perfect.2.ne').mpr high,by omega⟩

theorem two_repeated {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (few : ((PrimeCoordinates.repeated n).erase 2).card ≤ 2)
    (many : 3 ≤ weight (n.factorization 2)) :
    3^(weight (n.factorization 2)+(n.factorization 2).factorization 3) ∣ n := by
  have b := (bounded_repetitions perfect odd few many).2
  exact (Nat.prime_three.pow_dvd_iff_le_factorization perfect.2.ne').mpr (by omega)

private theorem power_le_weight {a q j : ℕ} (an : a ≠ 0) (prime : q.Prime) (res : q%6=5)
    (div : q^j ∣ a) : j ≤ weight a := by
  by_cases zero : j=0
  · simp [zero]
  have pf := Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self q zero).trans div,an⟩
  have inQ : q ∈ badDivisors a := mem_filter.mpr ⟨pf,res⟩
  exact ((prime.pow_dvd_iff_le_factorization an).mp div).trans
    (Finset.single_le_sum (f:=fun q ↦ a.factorization q) (fun _ _ ↦ Nat.zero_le _) inQ)

/-- Any one prime congruent to 5 modulo 6 may supply the entire count through
a power dividing the binary exponent. There is no bound on the prime or its exponent. -/
theorem prime_power_family {n q s : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (few : ((PrimeCoordinates.repeated n).erase 2).card ≤ 2)
    (prime : q.Prime) (res : q % 6 = 5) (hs : 3 ≤ s) (div : q^s ∣ n.factorization 2) :
    3^(s+(n.factorization 2).factorization 3) ∣ n := by
  have count := power_le_weight odd.pos.ne' prime res div
  exact (pow_dvd_pow 3 (Nat.add_le_add_right count _)).trans (two_repeated perfect odd few (hs.trans count))

/-- With at most two repeated odd primes, a repeated odd source and the prime 3
use both places. Every indexed witness must then contribute to the power of 3. -/
theorem odd_source_two_repeated {n b : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (base : b % 3 = 2) (ne : b ≠ 2) (odd : Odd (n.factorization b))
    (rep : 2 ≤ n.factorization b) (few : ((PrimeCoordinates.repeated n).erase 2).card ≤ 2)
    (high : 3 ≤ sourceWeight b (n.factorization b) + (b+1).factorization 3 +
      (n.factorization b).factorization 3) :
    3^(sourceWeight b (n.factorization b) + (b+1).factorization 3 +
      (n.factorization b).factorization 3) ∣ n := by
  let R := (PrimeCoordinates.repeated n).erase 2
  have cap := source_budget perfect base odd
  have source : b ∈ R := by
    apply mem_erase.mpr
    refine ⟨ne,mem_filter.mpr ⟨?_,by omega⟩⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have inR : witnesses n b ⊆ R.erase b := by
    intro p hp
    exact mem_erase.mpr ⟨(mem_filter.mp hp).2.1,repeated_witness n b hp⟩
  have count := card_le_card inR
  rw [card_erase_of_mem source] at count
  change R.card ≤ 2 at few
  have v3 : 2 ≤ n.factorization 3 := by omega
  have three : 3 ∈ R.erase b := by
    apply mem_erase.mpr
    refine ⟨by omega,mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨?_,by omega⟩⟩⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have avoid : witnesses n b ⊆ (R.erase b).erase 3 := by
    intro p hp
    have res := (mem_filter.mp hp).2.2.1
    exact mem_erase.mpr ⟨by omega,inR hp⟩
  have tighter := card_le_card avoid
  rw [card_erase_of_mem three,card_erase_of_mem source] at tighter
  exact (Nat.prime_three.pow_dvd_iff_le_factorization perfect.2.ne').mpr (by omega)

end PrimePowerWitnessBudget
#print axioms PrimePowerWitnessBudget.layer_away
#print axioms PrimePowerWitnessBudget.layer
#print axioms PrimePowerWitnessBudget.source_budget
#print axioms PrimePowerWitnessBudget.valuation_balance
#print axioms PrimePowerWitnessBudget.budget
#print axioms PrimePowerWitnessBudget.bounded_repetitions
#print axioms PrimePowerWitnessBudget.two_repeated
#print axioms PrimePowerWitnessBudget.prime_power_family
#print axioms PrimePowerWitnessBudget.odd_source_two_repeated
