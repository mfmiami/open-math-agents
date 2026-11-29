import OMAReductions.R_Erdos1052_erdos_1052_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-!
# Classifying unitary perfect numbers by their powerful parts

The powerful part of n is the product of the full prime powers whose
exponents are at least two. The classification below imposes no bound
on n itself.

Each powerful part has a decomposition a^2 b^3. The proof checks all
positive a and b within the stated bound. R2.small_two_exponent deals
with the case where 32 does not divide the powerful part. In the other
cases the certificate supplies the factorization of the powerful part
and a sequence of forced primes. All arithmetic checks use the kernel.

For an unknown remaining odd squarefree support S, write its abundancy
ratio as v/u in lowest terms. A prime in u must belong to S. Removing
it changes the ratio by the factor p/(1+p). A forced prime that already
divides the accumulated integer rules out a completion. If u reaches 1,
R2.max_dvd_denominator forces S to be empty, so the last equality tests
the candidate directly. Positive witnesses are checked using the
Subbarao-Warren product formula from R1.

The powerful-part decomposition and factorization certificates build
on PrimeCoordinates and the two published project reductions.
-/

namespace PrimeCoordinates
open Finset
open OMA.R_Erdos1052_erdos_1052_R1
def repeated (n : ℕ) := n.primeFactors.filter (fun p ↦ n.factorization p≠1)
def simple (n : ℕ) := n.primeFactors \ repeated n
def core (n : ℕ) := ∏ p∈repeated n, p^n.factorization p
def sigma (n : ℕ) := ∏ p∈n.primeFactors, (1+p^n.factorization p)

theorem repeated_sub (n : ℕ) : repeated n ⊆ n.primeFactors := filter_subset _ _
theorem simple_sub (n : ℕ) : simple n ⊆ n.primeFactors := sdiff_subset

theorem exponent_one {p n : ℕ} (h : p∈simple n) : n.factorization p=1 := by
  obtain ⟨pm,out⟩ := mem_sdiff.mp h
  by_contra ne
  exact out (mem_filter.mpr ⟨pm,ne⟩)

theorem split_base {n : ℕ} (hn : n≠0) : (∏ p∈simple n,p)*core n=n := by
  have step : (∏ p∈simple n,p) = ∏ p∈simple n,p^n.factorization p :=
    Finset.prod_congr rfl (fun p hp ↦ by rw [exponent_one hp,pow_one])
  rw [step]
  exact (Finset.prod_sdiff (repeated_sub n)).trans (prod_primeFactors_pow_self hn)

theorem split_sigma (n : ℕ) : (∏ p∈simple n,(p+1))*sigma (core n)=sigma n := by
  have fac := primeFactors_ppart (repeated_sub n)
  change (core n).primeFactors=repeated n at fac
  have part : sigma (core n) = ∏ p∈repeated n,(1+p^n.factorization p) := by
    rw [sigma,fac]
    apply Finset.prod_congr rfl
    intro p hp
    have f := factorization_ppart (repeated_sub n) p
    change (core n).factorization p=_ at f
    rw [f,if_pos hp]
  rw [part]
  have step : (∏ p∈simple n,(p+1)) = ∏ p∈simple n,(1+p^n.factorization p) :=
    Finset.prod_congr rfl (fun p hp ↦ by rw [exponent_one hp,pow_one,Nat.add_comm])
  rw [step]
  exact Finset.prod_sdiff (repeated_sub n)

/-- Write each repeated exponent as twice a nonnegative integer plus three times 0 or 1. -/
def halfExponent (e : ℕ) := (e-3*(e%2))/2
def squareBase (n : ℕ) := ∏ p∈repeated n,p^(halfExponent (n.factorization p))
def cubeBase (n : ℕ) := ∏ p∈repeated n,p^(n.factorization p%2)

theorem exponents_split {e : ℕ} (large : 2≤e) : 2*halfExponent e + 3*(e%2) = e := by
  unfold halfExponent
  omega

theorem split_core (n : ℕ) : (squareBase n)^2*(cubeBase n)^3=core n := by
  rw [squareBase,cubeBase,← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pm := repeated_sub n hp
  have pos : n.factorization p≠0 := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization];exact pm)
  have ne := (Finset.mem_filter.mp hp).2
  have eq := exponents_split (e:=n.factorization p) (by omega)
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  omega

theorem bases_positive (n : ℕ) : 0<squareBase n ∧ 0<cubeBase n := by
  constructor <;> apply Finset.prod_pos <;> intro p hp
  all_goals exact pow_pos (Nat.prime_of_mem_primeFactors (repeated_sub n hp)).pos _
end PrimeCoordinates

namespace CoreRows
open Finset PrimeCoordinates
def factorSigma (l : List ℕ) := ∏ p∈l.toFinset, (1+p^(l.count p))
theorem factor_info (l : List ℕ) (hf : ∀ p∈l,Nat.Prime p) :
    l.toFinset = l.prod.primeFactors ∧ factorSigma l=sigma l.prod := by
  have perm := Nat.primeFactorsList_unique (n:=l.prod) (l:=l) rfl hf
  have supp : l.toFinset=l.prod.primeFactors := by
    ext p
    simpa only [Nat.primeFactors,List.mem_toFinset] using (perm.mem_iff (a:=p))
  have count (p : ℕ) : l.count p=l.prod.factorization p :=
    (perm.count_eq p).trans Nat.primeFactorsList_count_eq
  exact ⟨supp,by simp only [factorSigma,sigma,count,supp]⟩
end CoreRows

namespace CoreRows
open Finset PrimeCoordinates
/-- Test a block of candidate divisors. A balanced split keeps the proof
depth logarithmic in the number of trial divisions. -/
def trialBlock (n : ℕ) : ℕ → ℕ → Bool
  | 0,d => decide (n<d*d ∨ ¬ d∣n)
  | k+1,d => if n<d*d then true else trialBlock n k d && trialBlock n k (d+2^k)

theorem trialBlock_sound {n : ℕ} (k : ℕ) {d : ℕ} (ok : trialBlock n k d=true) :
    ∀ m, d ≤ m → m<d+2^k → m*m≤n → ¬m∣n := by
  induction k generalizing d with
  | zero =>
    intro m ge lt sq
    simp only [pow_zero] at lt
    have eq : m=d := by omega
    subst m
    exact (of_decide_eq_true ok).resolve_left (not_lt.mpr sq)
  | succ k ih =>
    intro m ge lt sq
    have small := not_lt.mpr ((Nat.mul_self_le_mul_self ge).trans sq)
    simp only [trialBlock,if_neg small,Bool.and_eq_true] at ok
    rw [pow_succ] at lt
    by_cases low : m<d+2^k
    · exact ih ok.1 m ge low sq
    · exact ih ok.2 m (by omega) (by omega) sq

def checkPrime (n : ℕ) :=
  let k := n.log2/2+1
  decide (2≤n ∧ n<(2+2^k)*(2+2^k)) && trialBlock n k 2

theorem checkPrime_sound {n : ℕ} (ok : checkPrime n=true) : Nat.Prime n := by
  simp only [checkPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lo,cap⟩,test⟩ := ok
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo,fun m hm le ↦ trialBlock_sound _ test m hm ?_ (Nat.le_sqrt.mp le)⟩
  by_contra! large
  have sq := (Nat.mul_self_le_mul_self large).trans (Nat.le_sqrt.mp le)
  omega

theorem divide_balance {u v X Y : ℕ} (pos : 0<u) (balance : u*X=v*Y) :
    (u/u.gcd v)*X=(v/u.gcd v)*Y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left v pos)
  simpa only [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left u v),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)] using balance

def replay (known : List ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [],u,v,m => decide (u=1 ∧ (v≠1 ∨ m∈known))
  | p::ps,u,v,m =>
    (checkPrime p && decide (p∣u ∧ ¬p∣v)) &&
    (decide (p∣m) ||
      let a := u*(1+p)
      let b := v*p
      replay known ps (a/a.gcd b) (b/a.gcd b) (m*p))

theorem replay_sound {known : List ℕ} (ps : List ℕ) {S : Finset ℕ} {u v m n : ℕ}
    (hp : ∀ p∈S,Nat.Prime p ∧ p≠2) (away : ∀ p∈S,¬p∣m)
    (balance : u*(∏ p∈S,(1+p))=v*∏ p∈S,p)
    (base : m*(∏ p∈S,p)=n) (pos : 0<u)
    (ok : replay known ps u v m=true) : n∈known := by
  induction ps generalizing S u v m with
  | nil =>
    obtain ⟨rfl,last⟩ := of_decide_eq_true ok
    have empty : S=∅ := by
      by_contra ne
      have non := Finset.nonempty_iff_ne_empty.mpr ne
      have div := OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator non hp balance
      exact (hp _ (Finset.max'_mem S non)).1.not_dvd_one div
    subst S
    simp only [Finset.prod_empty,Nat.mul_one] at base balance
    exact base ▸ last.resolve_left (not_not.mpr balance.symm)
  | cons p ps ih =>
    simp only [replay,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨primeCheck,du,notv⟩,next⟩ := ok
    have prime := checkPrime_sound primeCheck
    have ds : p∣∏ q∈S,q := prime.dvd_mul.mp
      (balance ▸ dvd_mul_of_dvd_left du (∏ q∈S,(1+q))) |>.resolve_left notv
    obtain ⟨q,mem,div⟩ := (prime.prime.dvd_finsetProd_iff _).mp ds
    have inS : p∈S := (Nat.prime_dvd_prime_iff_eq prime (hp q mem).1).mp div ▸ mem
    have go := next.resolve_left (away p inS)
    let A := u*(1+p)
    let B := v*p
    have AP : 0<A := Nat.mul_pos pos (by omega)
    have after : A*(∏ q∈S.erase p,(1+q))=B*∏ q∈S.erase p,q := by
      dsimp [A,B]
      rw [Nat.mul_assoc,Nat.mul_assoc,Finset.mul_prod_erase S (fun q : ℕ ↦ 1+q) inS,Finset.mul_prod_erase S (fun q : ℕ ↦ q) inS]
      exact balance
    apply ih (S:=S.erase p) (u:=A/A.gcd B) (v:=B/A.gcd B) (m:=m*p)
      (fun q hq ↦ hp q (Finset.mem_of_mem_erase hq)) _ (divide_balance AP after) _ _ go
    · intro q hq d
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      exact ne ((Nat.prime_dvd_prime_iff_eq (hp q mem).1 prime).mp
        (((hp q mem).1.dvd_mul.mp d).resolve_left (away q mem)))
    · rw [Nat.mul_assoc,Finset.mul_prod_erase S (fun q : ℕ ↦ q) inS]; exact base
    · exact Nat.div_pos (Nat.le_of_dvd AP (Nat.gcd_dvd_left A B)) (Nat.gcd_pos_of_pos_left B AP)

def peelTest (known : List ℕ) (value : ℕ) (factors steps : List ℕ) : Bool :=
  (value == factors.prod) && factors.all checkPrime && decide (2∣value) &&
    replay known steps ((factorSigma factors)/((factorSigma factors).gcd (2*value))) ((2*value)/((factorSigma factors).gcd (2*value))) value

theorem peel_sound {known : List ℕ} {n value : ℕ} {factors steps : List ℕ}
    (checked : peelTest known value factors steps=true)
    (h : Erdos1052.IsUnitaryPerfect n) (same : core n=value) : n∈known := by
  simp only [peelTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨⟨⟨quantity,primes⟩,even⟩,go⟩ := checked
  have info := factor_info factors (fun p hp ↦ checkPrime_sound (primes p hp))
  have sg : (factorSigma factors)=sigma (core n) := by rw [same,quantity]; exact info.2
  have away (p) (hp : p∈simple n) : ¬p∣value := by
    intro dvd
    have prime := Nat.prime_of_mem_primeFactors (simple_sub n hp)
    have nz : core n≠0 := OMA.R_Erdos1052_erdos_1052_R1.ppart_ne_zero (repeated_sub n)
    have inCore := Nat.mem_primeFactors.mpr ⟨prime,same.symm ▸ dvd,nz⟩
    have pf := OMA.R_Erdos1052_erdos_1052_R1.primeFactors_ppart (repeated_sub n)
    exact (Finset.mem_sdiff.mp hp).2 (pf ▸ inCore)
  have balance : (factorSigma factors)*(∏ p∈simple n,(1+p))=(2*value)*∏ p∈simple n,p := by
    have sum := split_sigma n
    have actual := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
    change sigma n=2*n at actual
    calc
      _ = sigma n := by simpa only [sg,Nat.add_comm 1,mul_comm (sigma (core n))] using sum
      _ = 2*n := actual
      _ = _ := by rw [← same,Nat.mul_assoc,Nat.mul_comm (core n),split_base h.2.ne']
  have sp : 0<(factorSigma factors) := Finset.prod_pos (fun _ _ ↦ by omega)
  apply replay_sound steps (S:=simple n) (u:=(factorSigma factors)/(factorSigma factors).gcd (2*value))
    (v:=(2*value)/(factorSigma factors).gcd (2*value)) (m:=value)
    (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors (simple_sub n hp),fun eq ↦ away p hp (eq ▸ even)⟩)
    away (divide_balance sp balance) _ _ go
  · rw [←same,mul_comm,split_base h.2.ne']
  · exact Nat.div_pos (Nat.le_of_dvd sp (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ sp)
end CoreRows

namespace CoreRows
open PrimeCoordinates
def takeFactors (d : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0,z => ([],z)
  | k+1,z =>
    let tail := takeFactors d k (z/d)
    (z%d :: tail.1,tail.2)


def cell (known : List ℕ) (value z : ℕ) : Bool :=
  if z=0 then decide (¬ 32∣value) && known.contains 6 && known.contains 60 && known.contains 90
  else
    let raw := (z-2)/2
    let d := 2^(raw%64)
    let f := takeFactors d (raw/64%64) (raw/262144)
    let s := takeFactors d (raw/4096%64) f.2
    peelTest known value f.1 s.1

theorem small_core {known : List ℕ} {value n : ℕ} (no : ¬32∣value)
    (six : 6∈known) (sixty : 60∈known) (ninety : 90∈known)
    (h : Erdos1052.IsUnitaryPerfect n) (same : core n=value) : n∈known := by
  have small : n.factorization 2<5 := by
      by_contra! high
      have present : 2∈n.primeFactors := by
        rw [← Nat.support_factorization,Finsupp.mem_support_iff]
        omega
      have repeatedTwo : 2∈repeated n := Finset.mem_filter.mpr ⟨present,by omega⟩
      have part := OMA.R_Erdos1052_erdos_1052_R1.factorization_ppart (repeated_sub n) 2
      change (core n).factorization 2 = _ at part
      rw [if_pos repeatedTwo] at part
      have powDiv : 2^5∣core n := (Nat.prime_two.pow_dvd_iff_le_factorization
        (OMA.R_Erdos1052_erdos_1052_R1.ppart_ne_zero (repeated_sub n))).mpr (part.symm ▸ high)
      exact no (same ▸ powDiv)
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent h small with rfl|rfl|rfl <;> assumption

theorem cell_sound {known : List ℕ} {value z n : ℕ} (ok : cell known value z=true)
    (h : Erdos1052.IsUnitaryPerfect n) (same : core n=value) : n∈known := by
  by_cases zero : z=0
  · simp only [cell,if_pos zero,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
    exact small_core ok.1.1.1 ok.1.1.2 ok.1.2 ok.2 h same
  · simp only [cell,if_neg zero] at ok
    exact peel_sound ok h same

def cells (known : List ℕ) (b : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | a,z::zs => cell known (a^2*b^3) z && cells known b (a+1) zs

def Segment (known : List ℕ) (b start stop : ℕ) :=
  ∀ a, start≤a → a<stop → ∀ n, Erdos1052.IsUnitaryPerfect n → core n=a^2*b^3 → n∈known

theorem segment_certificate (known : List ℕ) (b start : ℕ) (zs : List ℕ)
    (ok : cells known b start zs=true) : Segment known b start (start+zs.length) := by
  induction zs generalizing start with
  | nil => intro a l r; simp at r; omega
  | cons z zs ih =>
    simp only [cells,Bool.and_eq_true] at ok
    obtain ⟨checked,tail⟩ := ok
    intro a left right n hn eq
    by_cases atStart : a=start
    · subst a; exact cell_sound checked hn eq
    · apply ih (start+1) tail a (by omega) _ n hn eq
      simp at right; omega

theorem join_segments {known : List ℕ} {b l m r : ℕ}
    (x : Segment known b l m) (y : Segment known b m r) : Segment known b l r := by
  intro a L R
  by_cases h : a < m
  · exact x a L h
  · exact y a (by omega) R

def Band (known : List ℕ) (L lo hi : ℕ) :=
  ∀ b, lo≤b → b<hi → ∀ a, 0<a → a^2*b^3≤L → ∀ n,
    Erdos1052.IsUnitaryPerfect n → core n=a^2*b^3 → n∈known

theorem one_band {known : List ℕ} {L b stop : ℕ}
    (done : L<stop^2*b^3) (proof : Segment known b 1 stop) :
    Band known L b (b+1) := by
  intro d left right a pos bound
  have ed : d=b := by omega
  subst d
  apply proof a pos
  by_contra! bad
  have h := Nat.mul_le_mul_right (b^3) (Nat.pow_le_pow_left bad 2)
  omega

theorem join_bands {known : List ℕ} {L l m r : ℕ}
    (x : Band known L l m) (y : Band known L m r) : Band known L l r := by
  intro b left right
  by_cases h : b < m
  · exact x b left h
  · exact y b (by omega) right

theorem of_bands {known : List ℕ} {L stop : ℕ} (endBound : L<stop^3)
    (proof : Band known L 1 stop) {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (bound : core n≤L) : n∈known := by
  obtain ⟨apos,bpos⟩ := bases_positive n
  have rep := split_core n
  have size := rep.le.trans bound
  have ble : (cubeBase n)^3≤L :=
    (Nat.le_mul_of_pos_left _ (pow_pos apos 2)).trans size
  have fin : cubeBase n < stop := by
    by_contra! large
    have := Nat.pow_le_pow_left large 3
    omega
  exact proof _ bpos fin _ apos size n unitary rep.symm
end CoreRows

namespace CoreRows
open PrimeCoordinates Finset
theorem witness (l : List ℕ) {n L : ℕ} (pos : 0<n) (prod : l.prod=n)
    (primes : l.all (fun p ↦ decide (Nat.Prime p))=true)
    (balance : (∏ p∈l.toFinset, (1+p^(l.count p)))=2*n)
    (cap : (∏ p∈l.toFinset.filter (fun p ↦ l.count p≠1),p^(l.count p))≤L) :
    Erdos1052.IsUnitaryPerfect n ∧ core n≤L := by
  have perm := Nat.primeFactorsList_unique prod (fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp primes p hp))
  have supp : l.toFinset=n.primeFactors := by
    ext p
    simpa only [Nat.primeFactors,List.mem_toFinset] using (perm.mem_iff (a:=p))
  have cnt (p : ℕ) : l.count p=n.factorization p :=
    (perm.count_eq p).trans Nat.primeFactorsList_count_eq
  simp only [cnt,supp] at balance cap
  have identity := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add pos.ne',balance] at identity
  exact ⟨⟨by omega,pos⟩,cap⟩
end CoreRows

#print axioms CoreRows.peel_sound
#print axioms CoreRows.of_bands
