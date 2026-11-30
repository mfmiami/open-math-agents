import Bang
import ForcedOddPowers

/-!
# Consecutive exponents forcing odd prime powers

For any length, threshold and power, a periodically recurring block of exponents
forces that many distinct large odd prime powers at every offset. The starting
points may be restricted to a given arithmetic progression. The exponents occur
in the shifts 2^a + 1 independently of the existence of a unitary perfect number.

The refinement step selects a prime q larger than the old period and asks for a
prime p at which 2 has order 2cq, where c is the current exponent. Then p divides
2^(cq) + 1 and p exceeds the old period. Multiplication of the exponent by p^h
lifts the valuation. Euler's theorem lets the multiplier q p^h be raised to a
positive power congruent to one modulo the old period. Passing to a suitable
subprogression preserves all previous divisibilities. Iteration handles the
primes at one offset, then all offsets of the block.
-/
namespace ConsecutiveForcedPowers

private structure Progression where
  start : ℕ
  step : ℕ
  start_pos : 0 < start
  step_pos : 0 < step

private def Progression.term (P : Progression) (t : ℕ) := P.start + P.step * t
private def Refines (Q P : Progression) := ∀ t, ∃ s, Q.term t = P.term s

private theorem lift_power {p d : ℕ} (hp : p.Prime) (odd : Odd p) (dv : p ∣ 2^d + 1)
    (h : ℕ) : p^h ∣ 2^(d*p^h)+1 := by
  have away : ¬p ∣ 2^d := fun bad ↦ hp.not_dvd_one (by simpa using Nat.dvd_sub dv bad)
  have eq := Nat.emultiplicity_pow_add_pow hp odd dv away (odd.pow (n:=h))
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [pow_mul, ← one_pow (p^h) (M:=ℕ), eq, emultiplicity_pow_self_of_prime hp.prime]
  exact le_add_self

private theorem persist {d j : ℕ} (oj : Odd j) : 2^d+1 ∣ 2^(d*j)+1 := by
  simpa only [pow_mul,one_pow] using oj.nat_add_dvd_pow_add_pow (2^d) 1

/-- For one offset in any progression, adjoin one large prime without losing the old congruence. -/
private theorem refine_one (P : Progression) (i B h : ℕ) :
    ∃ Q : Progression, Refines Q P ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ B < p ∧
      ∀ t, p^h ∣ 2^(Q.term t+i)+1 := by
  let c := P.start+i
  have hc : 0<c := Nat.add_pos_left P.start_pos _
  obtain ⟨q,large,hq⟩ := Nat.exists_infinite_primes (P.step+B+5)
  have oq := hq.odd_of_ne_two (by omega)
  have cq : q ≤ c*q := Nat.le_mul_of_pos_left q hc
  obtain ⟨p,hp,ord⟩ := PrimeFeedback.bang_order (b:=2) (n:=2*(c*q)) (by decide)
    (by omega) (Or.inr (by omega))
  obtain ⟨np,div,bound⟩ := PrimeFeedback.half_order_output (Nat.mul_pos hc hq.pos) hp ord
  have order_le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) bound
  have op := hp.odd_of_ne_two np
  let u := q*p^h
  have ou : Odd u := oq.mul (op.pow)
  have cop : u.Coprime P.step :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt P.step_pos (by omega))).mul_left
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt P.step_pos (by omega))).pow_left h)
  let e := P.step.totient-1
  have he : P.step.totient = e+1 := by have := Nat.totient_pos.mpr P.step_pos; dsimp [e]; omega
  let v := u^(e+1)
  have vpos : 0 < v := by have := hq.pos; have := hp.pos; dsimp [v,u]; positivity
  have congr : c ≡ c*v [MOD P.step] := by
    have eq := (Nat.ModEq.pow_totient cop).symm.mul_left c
    simpa only [he,Nat.mul_one] using eq
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_mul_of_pos_right c vpos)).mp congr
  let Q : Progression := ⟨P.term s, P.step*(2*(c*v)), Nat.add_pos_left P.start_pos _,
    Nat.mul_pos P.step_pos (by positivity)⟩
  refine ⟨Q,fun t ↦ ⟨s+2*(c*v)*t, by dsimp [Q,Progression.term]; ring⟩,
    p,hp,op,by omega,?_⟩
  intro t
  have exp_eq : Q.term t+i = (c*q*p^h)*(u^e*(2*(P.step*t)+1)) := by
    calc
      Q.term t+i = (c+P.step*s)+c*v*(2*(P.step*t)) := by dsimp [Q,c,Progression.term]; ring
      _ = c*v*(2*(P.step*t)+1) := by rw [←hs]; ring
      _ = _ := by dsimp [v]; rw [pow_succ]; dsimp [u]; ring
  rw [exp_eq]
  exact (lift_power hp op div h).trans (persist ((ou.pow).mul ⟨_,rfl⟩))

private def Witnesses (P : Progression) (i k h B : ℕ) :=
  ∃ S : Finset ℕ, S.card = k ∧ ∀ p∈S, p.Prime ∧ Odd p ∧ B < p ∧
    ∀ t, p^h ∣ 2^(P.term t+i)+1

private theorem keep {P Q : Progression} (sub : Refines Q P) {i k h B : ℕ}
    (w : Witnesses P i k h B) : Witnesses Q i k h B := by
  obtain ⟨S,size,ok⟩ := w
  refine ⟨S,size,?_⟩
  intro p mem
  obtain ⟨prime,odd,large,all⟩ := ok p mem
  exact ⟨prime,odd,large,fun t ↦ by obtain ⟨s,eq⟩ := sub t; rw [eq]; exact all s⟩

private theorem refine_many (P : Progression) (i k h B : ℕ) :
    ∃ Q : Progression, Refines Q P ∧ Witnesses Q i k h B := by
  induction k with
  | zero => exact ⟨P,fun t ↦ ⟨t,rfl⟩,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨Q,sub,S,size,ok⟩ := ih
    obtain ⟨R,finer,p,hp,op,large,force⟩ := refine_one Q i (max B (S.sup id)) h
    have fresh : p∉S := by
      intro m
      have small : p ≤ S.sup id := Finset.le_sup (f:=id) m
      omega
    refine ⟨R,fun t ↦ ?_,insert p S,by simp [fresh,size],?_⟩
    · obtain ⟨s,eq⟩ := finer t
      obtain ⟨r,eq'⟩ := sub s
      exact ⟨r,eq.trans eq'⟩
    · intro q m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨hp,op,by omega,force⟩
      · obtain ⟨prime,odd,big,dv⟩ := ok q m
        exact ⟨prime,odd,big,fun t ↦ by obtain ⟨s,eq⟩ := finer t; rw [eq]; exact dv s⟩

private theorem intervals (base : Progression) (L k h B : ℕ) :
    ∃ P : Progression, Refines P base ∧ ∀ i < L, Witnesses P i k h B := by
  induction L with
  | zero => exact ⟨base,fun t ↦ ⟨t,rfl⟩,by simp⟩
  | succ L ih =>
    obtain ⟨P,baseSub,old⟩ := ih
    obtain ⟨Q,sub,new⟩ := refine_many P L k h B
    refine ⟨Q,fun t ↦ ?_,fun i hi ↦ ?_⟩
    · obtain ⟨s,eq⟩ := sub t
      obtain ⟨r,eq'⟩ := baseSub s
      exact ⟨r,eq.trans eq'⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact keep sub (old i lt)
      · exact new

/-- The block starts can be chosen inside any prescribed positive arithmetic progression.
At each offset the same set of primes works at every subsequent start. -/
theorem shifted_blocks_in_progression (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (L k h B : ℕ) :
    ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ (∀ t : ℕ, ∃ s : ℕ, A + M*t = a + m*s) ∧
      ∀ i < L, ∃ S : Finset ℕ, S.card = k ∧
        ∀ p∈S, p.Prime ∧ Odd p ∧ B < p ∧ ∀ t : ℕ, p^h ∣ 2^(A+M*t+i)+1 := by
  obtain ⟨P,sub,ok⟩ := intervals ⟨a,m,ha,hm⟩ L k h B
  exact ⟨P.start,P.step,P.start_pos,P.step_pos,sub,ok⟩

/-- There are periodically recurring runs of L consecutive exponents. At each offset
a fixed set of k odd primes above B divides the shifted power of two to order at least h. -/
theorem shifted_blocks (L k h B : ℕ) :
    ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ ∀ i < L, ∃ S : Finset ℕ, S.card = k ∧
      ∀ p∈S, p.Prime ∧ Odd p ∧ B < p ∧ ∀ t : ℕ, p^h ∣ 2^(A+M*t+i)+1 := by
  obtain ⟨A,M,ha,hm,_,ok⟩ := shifted_blocks_in_progression 1 1 (by decide) (by decide) L k h B
  exact ⟨A,M,ha,hm,ok⟩

/-- If the binary exponent of a unitary perfect number lands in one of the blocks,
the fixed prime powers for that offset divide the number itself. -/
theorem unitary_blocks (L k h B : ℕ) :
    ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ ∀ i < L, ∃ S : Finset ℕ, S.card = k ∧
      ∀ p∈S, p.Prime ∧ Odd p ∧ B < p ∧ ∀ n t : ℕ,
        Erdos1052.IsUnitaryPerfect n → n.factorization 2=A+M*t+i → p^h∣n := by
  obtain ⟨A,M,ha,hm,ok⟩ := shifted_blocks L k h B
  refine ⟨A,M,ha,hm,fun i hi ↦ ?_⟩
  obtain ⟨S,sz,all⟩ := ok i hi
  refine ⟨S,sz,fun p mem ↦ ?_⟩
  obtain ⟨hp,op,big,dv⟩ := all p mem
  refine ⟨hp,op,big,fun n t perfect eq ↦ ?_⟩
  have ap : 0 < A+M*t+i := by omega
  have block := ForcedOddPowers.unitary_block (d:=A+M*t+i) perfect ap 0 (j:=1) odd_one (by simpa using eq)
  exact (dv t).trans (by simpa using block)

/-- With fewer than k eligible prime powers, the exponent of 2 misses every one
of these recurring length-L intervals. -/
theorem excluded_blocks (L k h B : ℕ) (hh : 0 < h) :
    ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
      (n.primeFactors.filter (fun p ↦ Odd p ∧ B < p ∧ p^h ∣ n)).card < k →
      n.factorization 2 ∉ Finset.Ico (A + M*t) (A + M*t + L) := by
  obtain ⟨A,M,ha,hm,blocks⟩ := unitary_blocks L k h B
  refine ⟨A,M,ha,hm,?_⟩
  intro n t perfect few inside
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inside
  let i := n.factorization 2 - (A + M*t)
  have eq : n.factorization 2 = A + M*t + i := by dsimp [i]; omega
  obtain ⟨S,size,ok⟩ := blocks i (by omega)
  have sub : S ⊆ n.primeFactors.filter (fun p ↦ Odd p ∧ B < p ∧ p^h ∣ n) := by
    intro p mem
    obtain ⟨prime,odd,large,force⟩ := ok p mem
    have power := force n t perfect eq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime,(dvd_pow_self p hh.ne').trans power,perfect.2.ne'⟩,odd,large,power⟩
  exact (Nat.not_lt.mpr (size ▸ Finset.card_le_card sub)) few

private theorem repeat_seed {m d : ℕ} (div : m ∣ 2^d+1) (u v t : ℕ) :
    m ∣ 2^(d*(2*u+1)+(2*d*v)*t)+1 := by
  have eq : d*(2*u+1)+(2*d*v)*t = d*(2*(u+v*t)+1) := by ring
  rw [eq]
  exact div.trans (persist ⟨_,rfl⟩)

/-- A five-term block with a period small enough to check explicitly. -/
theorem five_squares (t : ℕ) :
    13^2 ∣ 2^(2106+7982520*t)+1 ∧ 43^2 ∣ 2^(2107+7982520*t)+1 ∧
    17^2 ∣ 2^(2108+7982520*t)+1 ∧ 3^2 ∣ 2^(2109+7982520*t)+1 ∧
    5^2 ∣ 2^(2110+7982520*t)+1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact repeat_seed (d:=78) (m:=13^2) (by decide +kernel) 13 51170 t
  · exact repeat_seed (d:=301) (m:=43^2) (by decide +kernel) 3 13260 t
  · exact repeat_seed (d:=68) (m:=17^2) (by decide +kernel) 15 58695 t
  · exact repeat_seed (d:=3) (m:=3^2) (by decide +kernel) 351 1330420 t
  · exact repeat_seed (d:=10) (m:=5^2) (by decide +kernel) 105 399126 t

end ConsecutiveForcedPowers
#print axioms ConsecutiveForcedPowers.shifted_blocks
#print axioms ConsecutiveForcedPowers.unitary_blocks
#print axioms ConsecutiveForcedPowers.shifted_blocks_in_progression
#print axioms ConsecutiveForcedPowers.five_squares
#print axioms ConsecutiveForcedPowers.excluded_blocks
