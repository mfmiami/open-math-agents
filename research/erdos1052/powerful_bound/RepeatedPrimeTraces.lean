import OddComponentCoordinates
import ForcedOddPowers

/-! Every repeated demand along an odd prime chain forces a squared prime on that chain. -/
namespace RepeatedPrimeTraces
open Finset PrimeCoordinates
open OMA.R_Erdos1052_erdos_1052_R1

def trace : List ℕ → ℕ → ℕ → Bool
  | [],_,_ => false
  | p::ps,u,seen => decide (p≠2 ∧ p∣u) && (decide (p∣seen) || trace ps ((u/p)*(p+1)) (seen*p))

private theorem conflict (ps : List ℕ) (pr : AxisCollisionCertificates.primePath ps)
    {u v seen : ℕ} {S : Finset ℕ} (primes : ∀ q∈S,Nat.Prime q) (fresh : ∀ q∈S,¬q∣seen)
    (away : ∀ p∈ps,p≠2 → ¬p∣v) (bal : u*(∏ q∈S,(q+1))∣v*∏ q∈S,q)
    (yes : trace ps u seen=true) : False := by
  induction ps generalizing S u seen with
  | nil => simp [trace] at yes
  | cons p ps ih =>
    simp only [trace,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨odd,div⟩,next⟩ := yes
    have pp := pr.1
    have pd := (dvd_mul_of_dvd_left div _).trans bal
    have rhs := (pp.dvd_mul.mp pd).resolve_left (away p (by simp) odd)
    obtain ⟨q,mem,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp rhs
    have hit : p∈S := (Nat.prime_dvd_prime_iff_eq pp (primes q mem)).mp dv ▸ mem
    apply ih pr.2 (S:=S.erase p) (fun q h ↦ primes q (mem_of_mem_erase h)) _ (fun q h ↦ away q (List.mem_cons_of_mem _ h)) _ (next.resolve_left (fresh p hit))
    · intro q h bad
      obtain ⟨ne,inside⟩ := mem_erase.mp h
      have vp := ((primes q inside).dvd_mul.mp bad).resolve_left (fresh q inside)
      exact ne ((Nat.prime_dvd_prime_iff_eq (primes q inside) pp).mp vp)
    · rw [←Finset.mul_prod_erase S (fun q : ℕ ↦ q+1) hit,←Finset.mul_prod_erase S (fun q : ℕ ↦ q) hit] at bal
      apply Nat.dvd_of_mul_dvd_mul_left pp.pos
      convert bal using 1
      · calc _ = ((u/p)*p)*((p+1)*(∏ q∈S.erase p,(q+1))) := by ring
             _ = _ := by rw [Nat.div_mul_cancel div]
      · ring

def oddRepeated (n : ℕ) := (repeated n).erase 2

theorem member {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    p∈oddRepeated n ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
  constructor
  · intro hit
    obtain ⟨odd,mem⟩ := mem_erase.mp hit
    obtain ⟨pf,ne⟩ := mem_filter.mp mem
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp pf
    have pos := prime.factorization_pos_of_dvd h.2.ne' div
    exact ⟨prime,odd,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  · rintro ⟨prime,odd,square⟩
    have high := (prime.pow_dvd_iff_le_factorization h.2.ne').mp square
    have mem := Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 2≠0)).trans square,h.2.ne'⟩
    exact mem_erase.mpr ⟨odd,mem_filter.mpr ⟨mem,by omega⟩⟩

private theorem seed {n d a : ℕ} (hd : 2≤d) (ha : n.factorization 2=a) (rem : a%(2*d)=d) :
    2^d+1∣sigma (core n) := by
  have eq := Nat.div_add_mod a (2*d)
  rw [rem] at eq
  have aa : a=d*(2*(a/(2*d))+1) := by calc a = 2*d*(a/(2*d))+d := eq.symm
                                  _ = _ := by ring
  have large : 2≤n.factorization 2 := by
    rw [ha,aa]; exact hd.trans (Nat.le_mul_of_pos_right _ (by omega))
  have pf : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have rep : 2∈repeated n := mem_filter.mpr ⟨pf,by omega⟩
  have coord := factorization_ppart (repeated_sub n) 2
  change (core n).factorization 2=_ at coord
  rw [if_pos rep,ha] at coord
  have mem : 2∈(core n).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,coord]; omega
  have term := Finset.dvd_prod_of_mem (fun p : ℕ ↦ 1+p^(core n).factorization p) mem
  rw [coord,aa] at term
  have odd : Odd (2*(a/(2*d))+1) := ⟨_,rfl⟩
  have div := odd.nat_add_dvd_pow_add_pow (2^d) 1
  exact (by simpa only [one_pow,←pow_mul,Nat.add_comm 1] using div : 2^d+1∣1+2^(d*(2*(a/(2*d))+1))).trans term

private theorem prime_mem {ps : List ℕ} (pr : AxisCollisionCertificates.primePath ps) {p : ℕ} (mem : p∈ps) : p.Prime := by
  induction ps with
  | nil => simp at mem
  | cons q qs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact pr.1
    · exact ih pr.2 rest

theorem hit {n d a : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hd : 2≤d)
    (ha : n.factorization 2=a) (rem : a%(2*d)=d) (ps : List ℕ) (pr : AxisCollisionCertificates.primePath ps)
    (yes : trace ps (2^d+1) 1=true) : ∃ p∈ps,p∈oddRepeated n := by
  by_contra! none
  have identity : sigma (core n)*(∏ q∈simple n,(q+1))=(2*core n)*∏ q∈simple n,q := by
    calc _ = sigma n := by simpa only [mul_comm (sigma (core n))] using split_sigma n
         _ = 2*n := prod_eq_two_mul h
         _ = _ := by conv_lhs => rw [←split_base h.2.ne']
                     ring
  apply conflict ps pr (S:=simple n) (v:=2*core n)
      (fun q mem ↦ Nat.prime_of_mem_primeFactors (simple_sub n mem))
      (fun q mem ↦ (Nat.prime_of_mem_primeFactors (simple_sub n mem)).not_dvd_one) _ _ yes
  · intro p mem odd dv
    have pp := prime_mem pr mem
    have dc := (pp.dvd_mul.mp dv).resolve_left (fun t ↦ odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp t))
    have pc := Nat.mem_primeFactors.mpr ⟨pp,dc,ppart_ne_zero (repeated_sub n)⟩
    have same := primeFactors_ppart (repeated_sub n)
    change (core n).primeFactors=repeated n at same
    exact none p mem (mem_erase.mpr ⟨odd,same ▸ pc⟩)
  · rw [←identity]; exact Nat.mul_dvd_mul_right (seed hd ha rem) _

/-- Check that no choice of at most k more primes can meet all the traces. -/
def cover : ℕ → List (List ℕ) → List ℕ → Bool
  | k,rows,seen =>
    match rows.find? (fun row ↦ row.all (fun p ↦ !seen.contains p)) with
    | none => false
    | some row =>
      match k with
      | 0 => true
      | j+1 => row.eraseDups.all (fun p ↦ cover j rows (p::seen))

private theorem cover_sound (k : ℕ) (rows : List (List ℕ)) (T : Finset ℕ) (seen : List ℕ)
    (hits : ∀ row∈rows,∃ p∈row,p∈T) (good : cover k rows seen=true) :
    k < (T \ seen.toFinset).card := by
  induction k generalizing seen with
  | zero =>
    unfold cover at good
    split at good
    next => contradiction
    next row eq =>
      obtain ⟨p,mem,inside⟩ := hits row (List.mem_of_find?_eq_some eq)
      have dis := List.find?_some eq
      have pnot : p∉seen := by simpa using List.all_eq_true.mp dis p mem
      exact card_pos.mpr ⟨p,mem_sdiff.mpr ⟨inside,by simpa using pnot⟩⟩
  | succ k ih =>
    unfold cover at good
    split at good
    next => contradiction
    next row eq =>
      obtain ⟨p,mem,inside⟩ := hits row (List.mem_of_find?_eq_some eq)
      have dis := List.find?_some eq
      have pnot : p∉seen := by simpa using List.all_eq_true.mp dis p mem
      have next := ih (p::seen) (List.all_eq_true.mp good p (List.mem_eraseDups.mpr mem))
      have keep : p∈T \ seen.toFinset := mem_sdiff.mpr ⟨inside,by simpa using pnot⟩
      have shaped : T \ (p::seen).toFinset = (T \ seen.toFinset).erase p := by
        ext q
        simp only [List.toFinset_cons,mem_sdiff,mem_insert,mem_erase]
        tauto
      rw [shaped,card_erase_of_mem keep] at next
      omega

def Valid (d : ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ row∈rows,AxisCollisionCertificates.primePath row ∧ trace row (2^d+1) 1=true

theorem lower {n d a k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hd : 2≤d)
    (ha : n.factorization 2=a) (rem : a%(2*d)=d) (rows : List (List ℕ))
    (valid : Valid d rows) (good : cover k rows []=true) : k < (oddRepeated n).card := by
  have hits (row) (m : row∈rows) := hit h hd ha rem row (valid row m).1 (valid row m).2
  simpa using cover_sound k rows (oddRepeated n) [] hits good

theorem valid_cons {d : ℕ} {row : List ℕ} {rows : List (List ℕ)}
    (pr : AxisCollisionCertificates.primePath row) (ok : trace row (2^d+1) 1=true)
    (rest : Valid d rows) : Valid d (row::rows) := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl|inside
  · exact ⟨pr,ok⟩
  · exact rest _ inside

abbrev Entry := ℕ × ℕ
def Holds (entry : Entry) : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  n.factorization 2 % (2*entry.1)=entry.1 → entry.2≤(oddRepeated n).card

def Verified : List Entry → Prop
  | [] => True
  | x::xs => Holds x ∧ Verified xs

theorem append {xs ys : List Entry} (left : Verified xs) (right : Verified ys) : Verified (xs++ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih => exact ⟨left.1,ih left.2⟩

def score : List Entry → ℕ → ℕ
  | [],_ => 0
  | (d,k)::xs,a => max (if a%(2*d)=d then k else 0) (score xs a)

theorem score_sound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (xs : List Entry) (ok : Verified xs) :
    score xs (n.factorization 2)≤(oddRepeated n).card := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨d,k⟩ := x
    apply max_le _ (ih ok.2)
    split
    next eq => exact ok.1 n h eq
    next => exact Nat.zero_le _

end RepeatedPrimeTraces
#print axioms RepeatedPrimeTraces.hit
#print axioms RepeatedPrimeTraces.member

#print axioms RepeatedPrimeTraces.lower

#print axioms RepeatedPrimeTraces.score_sound
