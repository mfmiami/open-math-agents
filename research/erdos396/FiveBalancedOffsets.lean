import Mathlib

/-!
# Five simultaneous quadratic pairs for Erdős problem 396

The family lies on the progression n + 1 ≡ 0 modulo 2431 · 18!.
For c = 1,...,5 two explicit primitive irreducible integer quadratics
satisfy n − (c − 1) = c p_c q_c. Their ten values have no fixed prime
divisor of the product. At every positive parameter where the ten values
are prime, the product of the five consecutive integers divides the central
binomial coefficient. Schinzel's Hypothesis H consequently gives arbitrarily
large such endpoints within this quartic family. Existence of simultaneous
prime values is conditional.

The construction extends the four-offset quartic in team note 231897 and
uses the full ratio criterion in note 235195. For A and d below, A+j*d is
a square at j = 0,1,2,4. This progression is obtained from the rational point
t = 393157080272500264439997790098793723253 / 381093857340954984920285647618876791660
on v² = t⁴ + 12t³ + 2t² − 12t + 1. Four sets of divisors were selected jointly
among the local square-root choices. For D=A+3d the remaining shift uses
Y=t+(t²-D)/B and the identity Y²-D=((t²-D)/B)*(((t+B)²-D)/B). All identities,
divisibilities, irreducibility certificates and prime residue tests used in the
theorems are verified below.

For the four-square progression literature, see González-Jiménez and Xarles,
On a conjecture of Rudin on squares in arithmetic progressions,
https://doi.org/10.1112/S1461157013000259 .
-/

namespace FiveOffsets
open Polynomial

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def Quad.value (q : Quad) (t : ℤ) := q.a*t^2+q.b*t+q.c
def Quad.disc (q : Quad) := q.b^2-4*q.a*q.c
def Quad.primitive (q : Quad) := q.a.natAbs.gcd (q.b.natAbs.gcd q.c.natAbs)
noncomputable def Quad.poly (q : Quad) (K : Type*) [CommRing K] : K[X] :=
  C (q.a:K)*X^2+C (q.b:K)*X+C (q.c:K)

theorem no_square {p : ℕ} [NeZero p] {d : ℤ} {r : ZMod p}
    (eq : (d:ZMod p)=r) (miss : ∀ t : ZMod p, t*t≠r) : ¬IsSquare d := by
  rintro ⟨u,rfl⟩
  rw [Int.cast_mul] at eq
  exact miss _ eq

theorem nonsquare_irreducible {q : Quad} (pos : 0 < q.a) (miss : ¬ IsSquare q.disc) :
    Irreducible (q.poly ℚ) := by
  have na : (q.a:ℚ)≠0 := by exact_mod_cast ne_of_gt pos
  have degree : (q.poly ℚ).natDegree=2 := by
    unfold Quad.poly
    compute_degree <;> simp_all
  apply irreducible_of_degree_le_three_of_not_isRoot (by simp [degree])
  intro x hx
  change (q.poly ℚ).eval x = 0 at hx
  simp [Quad.poly] at hx
  apply miss
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨2*(q.a:ℚ)*x+q.b,?_⟩
  unfold Quad.disc
  push_cast
  linear_combination -4*(q.a:ℚ)*hx

theorem primitive_nonzero {p : ℕ} [hp : Fact p.Prime] {q : Quad}
    (prim : q.primitive = 1) : q.poly (ZMod p) ≠ 0 := by
  intro e
  have ez (k : ℕ) := congrArg (fun f : (ZMod p)[X] ↦ f.coeff k) e
  have da : (q.a:ZMod p)=0 := by
    have h := ez 2
    simp only [Quad.poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h
    exact h
  have db : (q.b:ZMod p)=0 := by
    have h := ez 1
    simp only [Quad.poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h
    exact h
  have dc : (q.c:ZMod p)=0 := by
    have h := ez 0
    simp only [Quad.poly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h
    norm_num at h
    exact h
  have dv (n : ℤ) (hn : (n:ZMod p)=0) : p ∣ n.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn))
  have h := Nat.dvd_gcd (dv q.a da) (Nat.dvd_gcd (dv q.b db) (dv q.c dc))
  change p ∣ q.primitive at h
  rw [prim] at h
  exact hp.out.not_dvd_one h

theorem common_nonroot {p : ℕ} [hp : Fact p.Prime] (large : 20 < p)
    (f : Fin 5 × Bool → Quad) (prim : ∀ i, (f i).primitive=1) :
    ∃ z : ZMod p, ∀ i, ((f i).poly (ZMod p)).eval z ≠ 0 := by
  classical
  let P : (ZMod p)[X] := ∏ i, (f i).poly (ZMod p)
  have nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ primitive_nonzero (prim i))
  have bound : P.natDegree ≤ 20 := by
    calc
      _ ≤ ∑ i : Fin 5 × Bool, ((f i).poly (ZMod p)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin 5 × Bool, (2:ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold Quad.poly
        compute_degree
      _ = 20 := by decide
  by_contra! bad
  have subset : (Finset.univ : Finset (ZMod p)).val ⊆ P.roots := by
    intro v _
    obtain ⟨i,hi⟩ := bad v
    apply (mem_roots nz).mpr
    change eval v P = 0
    simp only [P,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have impossible := card_le_degree_of_subset_roots subset
  simp [ZMod.card] at impossible
  omega

end FiveOffsets

namespace FiveOffsets
open Polynomial

/-! The constant A and the step arise from four squares at offsets 0,1,2,4.
The source and the proof use integer arithmetic throughout the construction. -/
def start : ℤ := 84285432320467490344192622245062389817772948472179566935577383147536022093420454840819918497900143792945924757146999545079384648278410568925001319900789601
def stride : ℤ := 5597616420406200704128073783661656612964484580692709149164229253106481135211421938982691850448071910155777520883934210046963807715952252213867316269207280
def scale : ℤ := 5335959498012003372560262628540790231482022794035942318436275679097230067266269429643786087676625866612603135946638209093657270993112517722650604106120772903571429665474052000003798636195740435988068343968798651260362075304323400134653390723633517387593520652537209394875444302812438515494287001733287848281419599558534105628413988748913408589647963657409002987918921859989513121403384683848637876875515739406658999028214961933926595889106856342613533865006485448321021085400301649656590025141369762011025674395080539716248513607418856493216754115365262145234112
def period : ℤ := 39803086792154405025733875660778459563571084936939793070615065869974515685079427156545787532647940084819286373226989865956038837105679455129149925035290584706543737489271044623649131898459551317531026581111769283008132102044906369112056959699625578008657098855536263502515351578361752066538683995156802888695436410880000
def tBase : ℤ := 27410461740893632429540767347835840761900062991768634299428946136190035680487626656206483641207626557878663330478485329554974964018651452225060504673017817583735074392388127942530652805409211931322488037832442950742106240332269627905645435475574660687174613601207260098513025982582791081893624326475147847122511239485447
def yBase : ℤ := 27410461740893632429540767347835840761900062991768634299428946136190035680487626656206483641207626557878663330478485329554974964018651452225060504673017817583735074392388127942530652805409211931322488037832442950742106240332269627905645435475715466368538745919362251493166362171498717161464230753164692050891749620155111
def squareRoots : Fin 5 → ℤ := ![290319534858520139411521293758146553120010779091901790905594916949109849593551,299805017871405366256718418570891486077791856757901750903366512789565398457609,308999458189298273326768963989395691481342942007270358651435577346740464286369,0,326612764603731146276043303065650889232439079513617242176767016893186568451311]
def leftDivisors : Fin 5 → ℤ := ![101282971623489240269273382909857661905718903782166485092105419403179230789720,181108369337437025382660591702678392115080601724975877575671826661879686121154,256969543159768494653527801887976521038394675391890080593133930479594147943982,140805681364132318154991394653336188915926079570606426689544203769238380669664,119728855488159771949338690095624826374923754802557689146640273400102734430600]

def modulus : ℤ := 15564170478624768000

def form (i : Fin 5) (right : Bool) : Quad :=
  let l := leftDivisors i
  let r := (stride*((i.val:ℤ)+1))/l
  let denominator := if right then r else l
  let mid := 2*tBase*period
  let b := if i=3 then (if right then mid+2*scale*period else mid) else mid+scale*period
  let w := (yBase^2-(start+3*stride))/l
  let c := if i=3 then (if right then w else l)
           else if right then yBase+squareRoots i else yBase-squareRoots i
  ⟨scale*period^2/denominator,b/denominator,c/denominator⟩

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

def Quartic.value (p : Quartic) (k : ℤ) := p.a*k^4+p.b*k^3+p.c*k^2+p.d*k+p.e

def factorProduct (q r : Quad) (c j : ℤ) : Quartic :=
  ⟨c*(q.a*r.a),c*(q.a*r.b+q.b*r.a),c*(q.a*r.c+q.b*r.b+q.c*r.a),
   c*(q.b*r.c+q.c*r.b),c*(q.c*r.c)+j⟩

theorem product_value (q r : Quad) (c j k : ℤ) :
    (factorProduct q r c j).value k = c*q.value k*r.value k+j := by
  simp only [factorProduct,Quartic.value,Quad.value]
  ring

def endpoint := factorProduct (form 0 false) (form 0 true) 1 0

set_option maxRecDepth 10000 in
theorem product_certificate : ∀ i : Fin 5,
    factorProduct (form i false) (form i true) ((i.val:ℤ)+1) i.val = endpoint := by decide +kernel

theorem five_identities (i : Fin 5) (k : ℤ) :
    endpoint.value k-(i.val:ℤ) = ((i.val:ℤ)+1)*(form i false).value k*(form i true).value k := by
  rw [← product_certificate i,product_value]
  ring

def dividesCoefficients (p : Quartic) (m : ℤ) : Prop :=
  p.a % m=0 ∧ p.b % m=0 ∧ p.c % m=0 ∧ p.d % m=0 ∧ (p.e+1) % m=0

theorem endpoint_progression (k : ℤ) : modulus ∣ endpoint.value k+1 := by
  have h : dividesCoefficients endpoint modulus := by
    unfold dividesCoefficients
    decide +kernel
  obtain ⟨a,b,c,d,e⟩ := h
  rw [show endpoint.value k+1 = endpoint.a*k^4+endpoint.b*k^3+endpoint.c*k^2+endpoint.d*k+(endpoint.e+1) by unfold Quartic.value; ring]
  have dvd (u : ℤ) (hu : u%modulus=0) (v : ℤ) : modulus ∣ u*v :=
    dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr hu) _
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd _ a _) (dvd _ b _)) (dvd _ c _)) (dvd _ d _))
    (Int.dvd_iff_emod_eq_zero.mpr e)

/-- Strict versions of the two carry tests, with the fractions cleared. -/
def bands (c a b : ℤ) : Prop := 2*((c*a)%b)>b ∧ 2*((c*b)%a)>a

theorem carry_bands : ∀ i : Fin 5,
    2*((((i.val:ℤ)+1)*(form i false).a)%(form i true).a)>(form i true).a ∧
    2*((((i.val:ℤ)+1)*(form i true).a)%(form i false).a)>(form i false).a := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem arithmetic : ∀ i : Fin 5, ∀ b : Bool,
    0 < (form i b).a ∧ (form i b).primitive=1 ∧
      Nat.gcd (form i b).c.natAbs 9699690 = 1 := by decide +kernel

private theorem nonsq00 : ¬IsSquare (form 0 false).disc :=
  no_square (p:=41) (r:=24) (by decide +kernel) (by decide +kernel)
private theorem nonsq01 : ¬IsSquare (form 0 true).disc :=
  no_square (p:=31) (r:=6) (by decide +kernel) (by decide +kernel)
private theorem nonsq10 : ¬IsSquare (form 1 false).disc :=
  no_square (p:=29) (r:=17) (by decide +kernel) (by decide +kernel)
private theorem nonsq11 : ¬IsSquare (form 1 true).disc :=
  no_square (p:=29) (r:=3) (by decide +kernel) (by decide +kernel)
private theorem nonsq20 : ¬IsSquare (form 2 false).disc :=
  no_square (p:=37) (r:=24) (by decide +kernel) (by decide +kernel)
private theorem nonsq21 : ¬IsSquare (form 2 true).disc :=
  no_square (p:=29) (r:=19) (by decide +kernel) (by decide +kernel)
private theorem nonsq30 : ¬IsSquare (form 3 false).disc :=
  no_square (p:=29) (r:=14) (by decide +kernel) (by decide +kernel)
private theorem nonsq31 : ¬IsSquare (form 3 true).disc :=
  no_square (p:=29) (r:=18) (by decide +kernel) (by decide +kernel)
private theorem nonsq40 : ¬IsSquare (form 4 false).disc :=
  no_square (p:=31) (r:=17) (by decide +kernel) (by decide +kernel)
private theorem nonsq41 : ¬IsSquare (form 4 true).disc :=
  no_square (p:=29) (r:=18) (by decide +kernel) (by decide +kernel)

theorem all_irreducible (i : Fin 5) (b : Bool) : Irreducible ((form i b).poly ℚ) := by
  apply nonsquare_irreducible (arithmetic i b).1
  fin_cases i <;> cases b
  · exact nonsq00
  · exact nonsq01
  · exact nonsq10
  · exact nonsq11
  · exact nonsq20
  · exact nonsq21
  · exact nonsq30
  · exact nonsq31
  · exact nonsq40
  · exact nonsq41

theorem all_admissible (p : ℕ) [h : Fact p.Prime] :
    ∃ z : ZMod p, ∀ i : Fin 5, ∀ b : Bool, ((form i b).poly (ZMod p)).eval z ≠ 0 := by
  by_cases large : 20<p
  · obtain ⟨z,hz⟩ := common_nonroot large (fun i ↦ form i.1 i.2) (fun i ↦ (arithmetic i.1 i.2).2.1)
    exact ⟨z,fun i b ↦ hz (i,b)⟩
  · have pf : p.Prime := h.out
    have dvd : p ∣ 9699690 := by
      have bound : p ≤ 20 := by omega
      interval_cases p <;> norm_num at *
    refine ⟨0,?_⟩
    intro i b eq
    have ez : ((form i b).c:ZMod p)=0 := by simpa [Quad.poly] using eq
    have cv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ez)
    have cd : p ∣ (form i b).c.natAbs := by simpa using cv
    have bad := Nat.dvd_gcd cd dvd
    rw [(arithmetic i b).2.2] at bad
    exact pf.not_dvd_one bad

end FiveOffsets

namespace FiveOffsets

def difference (a : ℤ) (q : Quad) (b : ℤ) (r : Quad) : Quad :=
  ⟨a*q.a-b*r.a,a*q.b-b*r.b,a*q.c-b*r.c⟩
theorem difference_value (a b : ℤ) (q r : Quad) (k : ℤ) :
    (difference a q b r).value k = a*q.value k-b*r.value k := by
  unfold difference Quad.value
  ring

def threshold (q : Quad) (v : ℤ) : Prop := 0 ≤ q.a ∧ 0 ≤ 2*q.a+q.b ∧ v < q.a+q.b+q.c
instance (q : Quad) (v : ℤ) : Decidable (threshold q v) := by unfold threshold; infer_instance

theorem exceeds {q : Quad} {v k : ℤ} (h : threshold q v) (hk : 1 ≤ k) : v < q.value k := by
  obtain ⟨a,b,c⟩ := h
  have e : q.value k = q.a*(k-1)^2 + (2*q.a+q.b)*(k-1)+(q.a+q.b+q.c) := by unfold Quad.value; ring
  rw [e]
  linarith only [c,mul_nonneg a (sq_nonneg (k-1)),mul_nonneg b (sub_nonneg.mpr hk)]

def quotient (i : Fin 5) (b : Bool) : ℤ :=
  (((i.val:ℤ)+1)*(form i b).a)/(form i (!b)).a

theorem past_one : ∀ i : Fin 5, ∀ b : Bool,
    threshold (form i b) 120 ∧
    threshold (difference (2*((i.val:ℤ)+1)) (form i b) (2*quotient i b+1) (form i (!b))) 0 ∧
    threshold (difference (quotient i b+1) (form i (!b)) ((i.val:ℤ)+1) (form i b)) 0 := by decide +kernel

theorem distinct_cert : ∀ x y : Fin 5 × Bool, x ≠ y →
    threshold (difference 1 (form x.1 x.2) 1 (form y.1 y.2)) 0 ∨
    threshold (difference 1 (form y.1 y.2) 1 (form x.1 x.2)) 0 := by decide +kernel

theorem value_bands (i : Fin 5) (b : Bool) {k : ℤ} (hk : 1≤k) :
    (form i (!b)).value k < 2*((((i.val:ℤ)+1)*(form i b).value k) % (form i (!b)).value k) := by
  let v := ((i.val:ℤ)+1)*(form i b).value k
  let q := (form i (!b)).value k
  let m := quotient i b
  obtain ⟨_,lo,hi⟩ := past_one i b
  have hl := exceeds lo hk
  have hh := exceeds hi hk
  rw [difference_value] at hl hh
  have low : (2*m+1)*q < 2*v := by dsimp [m,q,v]; linarith only [hl]
  have high : v < (m+1)*q := by dsimp [m,q,v]; linarith only [hh]
  have qpos : 0<q := lt_trans (by decide : (0:ℤ)<120) (exceeds (past_one i (!b)).1 hk)
  have z : 0 ≤ v-m*q := by nlinarith only [low,qpos]
  have lt : v-m*q<q := by nlinarith only [high]
  have eq : v%q = v-m*q := by
    calc
      _ = (v-m*q)%q := by simp
      _ = _ := Int.emod_eq_of_lt z lt
  change q < 2*(v%q)
  rw [eq]
  nlinarith only [low]

theorem prime_payment {n i p c q : ℕ} (hp : p.Prime) (small : i < p)
    (repr : n=c*p*q+i) (band : p < 2*((c*q)%p)) : p ∣ n.centralBinom := by
  let r := (c*q)%p
  have rz : r < p := Nat.mod_lt _ hp.pos
  have eu := Nat.mod_add_div (c*q) p
  have decompose : n = (p*r+i)+((c*q)/p)*p^2 := by
    calc
      n = p*(c*q)+i := by rw [repr]; ring
      _ = p*(r+p*((c*q)/p))+i := by rw [show r+p*((c*q)/p)=c*q from eu]
      _ = _ := by ring
  have lt : p*r+i < p^2 := by
    have := Nat.mul_le_mul_left p (show r+1≤p by omega)
    nlinarith
  have m : n%p^2 = p*r+i := by rw [decompose,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp
    (show Nat.log p (n+n) < Nat.log p (n+n)+3 by omega)]
  apply ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide,by omega⟩,?_⟩⟩
  rw [m]
  have := Nat.mul_le_mul_left p (show p≤2*r by exact Nat.le_of_lt band)
  nlinarith

end FiveOffsets

namespace FiveOffsets

def primeValue (k : ℕ) (i : Fin 5 × Bool) : ℕ := ((form i.1 i.2).value k).toNat
def nValue (k : ℕ) : ℕ := (endpoint.value k).toNat

theorem cast_primeValue {k : ℕ} (hk : 1≤k) (i : Fin 5 × Bool) :
    (primeValue k i : ℤ)=(form i.1 i.2).value k :=
  Int.toNat_of_nonneg (le_trans (by decide : (0:ℤ)≤120) (exceeds (past_one i.1 i.2).1 (by exact_mod_cast hk)).le)

theorem large_values {k : ℕ} (hk : 1≤k) (i : Fin 5 × Bool) : 120 < primeValue k i := by
  have h := exceeds (past_one i.1 i.2).1 (by exact_mod_cast hk : (1:ℤ)≤k)
  rw [← cast_primeValue hk] at h
  exact_mod_cast h

theorem cast_nValue {k : ℕ} (hk : 1≤k) : (nValue k : ℤ)=endpoint.value k := by
  apply Int.toNat_of_nonneg
  have iden := five_identities 0 (k:ℤ)
  have a := cast_primeValue hk (0,false)
  have b := cast_primeValue hk (0,true)
  change ((primeValue k (0,false)):ℤ)=(form 0 false).value k at a
  change ((primeValue k (0,true)):ℤ)=(form 0 true).value k at b
  simp only [Fin.val_zero,Nat.cast_zero,sub_zero,zero_add,one_mul,← a,← b] at iden
  rw [iden]
  exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem as_product {k : ℕ} (hk : 1≤k) (i : Fin 5) :
    nValue k = (i.val+1)*primeValue k (i,false)*primeValue k (i,true)+i.val := by
  have h := five_identities i (k:ℤ)
  apply Int.ofNat_inj.mp
  push_cast
  rw [cast_nValue hk,cast_primeValue hk,cast_primeValue hk]
  change endpoint.value k = ((i.val:ℤ)+1)*(form i false).value k*(form i true).value k+i.val
  linarith only [h]

theorem progression_nat {k : ℕ} (hk : 1≤k) : 120 ∣ nValue k+1 := by
  have d := dvd_trans (by decide : (120:ℤ) ∣ modulus) (endpoint_progression (k:ℤ))
  rw [← cast_nValue hk] at d
  exact_mod_cast d

theorem different_values {k : ℕ} (hk : 1≤k) : Function.Injective (primeValue k) := by
  intro x y eq
  by_contra diff
  have hkz : (1:ℤ)≤k := by exact_mod_cast hk
  have e := congrArg (fun n : ℕ ↦ (n:ℤ)) eq
  change ((primeValue k x):ℤ)=((primeValue k y):ℤ) at e
  rw [cast_primeValue hk,cast_primeValue hk] at e
  rcases distinct_cert x y diff with lt|gt
  · have b := exceeds lt hkz
    rw [difference_value,e] at b
    omega
  · have b := exceeds gt hkz
    rw [difference_value,e] at b
    omega

theorem one_paid {k : ℕ} (hk : 1≤k) (i : Fin 5) (b : Bool)
    (hp : (primeValue k (i,b)).Prime) : primeValue k (i,b) ∣ (nValue k).centralBinom := by
  apply prime_payment (c:=i.val+1) (q:=primeValue k (i,!b)) (i:=i.val) hp
  · have := large_values hk (i,b)
    omega
  · cases b
    · exact as_product hk i
    · simpa [Nat.mul_right_comm] using as_product hk i
  · have h := value_bands i (!b) (by exact_mod_cast hk : (1:ℤ) ≤ k)
    simp only [Bool.not_not] at h
    have p := cast_primeValue hk (i,b)
    have q := cast_primeValue hk (i,!b)
    change ((primeValue k (i,b)):ℤ)=(form i b).value k at p
    change ((primeValue k (i,!b)):ℤ)=(form i (!b)).value k at q
    rw [← p,← q] at h
    exact_mod_cast h

private theorem product_of_paid {ι : Type*} [DecidableEq ι] {N : ℕ} {f : ι → ℕ}
    (inject : Function.Injective f) (prime : ∀ i, (f i).Prime) (paid : ∀ i, f i ∣ N) (s : Finset ι) :
    (∏ i ∈ s, f i) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni]
    have co : (f i).Coprime (∏ j ∈ s, f j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact (Nat.coprime_primes (prime i) (prime j)).mpr (fun eq ↦ ni (inject eq ▸ hj))
    exact co.mul_dvd_of_dvd_of_dvd (paid i) ih

/-- At every positive parameter where all ten displayed quadratics take prime
values, the five consecutive integers satisfy the central binomial divisibility. -/
theorem five_window {k : ℕ} (hk : 1≤k) (primes : ∀ i, (primeValue k i).Prime) :
    (nValue k).descFactorial 5 ∣ (nValue k).centralBinom := by
  let f := primeValue k
  have paid (i : Fin 5 × Bool) : f i ∣ (nValue k).centralBinom := one_paid hk i.1 i.2 (primes i)
  have co : Nat.Coprime 120 (∏ i, f i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    apply Nat.Coprime.symm
    apply (primes i).coprime_iff_not_dvd.mpr
    intro dvd
    have le := Nat.le_of_dvd (by decide : 0<120) dvd
    exact (not_le_of_gt (large_values hk i)) le
  have d := co.mul_dvd_of_dvd_of_dvd ((progression_nat hk).trans (Nat.succ_dvd_centralBinom _))
    (product_of_paid (different_values hk) primes paid Finset.univ)
  have factor (i : Fin 5) : nValue k - i.val = (i.val+1)*(f (i,false)*f (i,true)) := by
    rw [as_product hk i,Nat.add_sub_cancel,mul_assoc]
  have identity : (nValue k).descFactorial 5 = 120*∏ i, f i := by
    rw [Nat.descFactorial_eq_prod_range,← Fin.prod_univ_eq_prod_range]
    simp_rw [factor]
    rw [Finset.prod_mul_distrib]
    rw [show (∏ i : Fin 5, (i.val+1))=120 by decide]
    apply congrArg (fun z : ℕ ↦ 120*z)
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool,mul_comm]
  rwa [identity]

end FiveOffsets

namespace FiveOffsets

/-- The instance of Schinzel's Hypothesis H restricted to lists of ten
primitive irreducible quadratics with positive leading coefficients. -/
def SchinzelTenQuadratics : Prop :=
  ∀ f : Fin 5 × Bool → Quad,
    (∀ i, 0 < (f i).a ∧ (f i).primitive=1 ∧ Irreducible ((f i).poly ℚ)) →
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ z : ZMod p, ∀ i, ((f i).poly (ZMod p)).eval z ≠ 0) →
    ∀ L : ℕ, ∃ k : ℕ, L≤k ∧ ∀ i, ((f i).value k).toNat.Prime

theorem parameter_lt_endpoint {k : ℕ} (hk : 1 ≤ k) : k < nValue k := by
  let x : Quad := ⟨0,1,0⟩
  have hx : threshold (difference 1 (form 0 false) 1 x) 0 := by decide +kernel
  have step := exceeds hx (by exact_mod_cast hk : (1:ℤ)≤k)
  rw [difference_value] at step
  have ev : x.value k = k := by simp [x,Quad.value]
  rw [ev] at step
  have cast := cast_primeValue hk (0,false)
  change (primeValue k (0,false):ℤ)=(form 0 false).value k at cast
  have gt : k<primeValue k (0,false) := by
    have hh : (k:ℤ) < (primeValue k (0,false):ℤ) := by rw [cast]; linarith only [step]
    exact_mod_cast hh
  have g := large_values hk (0,true)
  have bound := Nat.le_mul_of_pos_right (primeValue k (0,false)) (show 0<primeValue k (0,true) by omega)
  rw [as_product hk 0]
  simpa only [Fin.val_zero,zero_add,one_mul,add_zero] using lt_of_lt_of_le gt bound

/-- Arbitrarily large endpoints on the specified progression, with five
simultaneous semiprime residuals and the full five-term divisibility,
assuming the ten-quadratic case of Hypothesis H. -/
theorem conditional_five (h : SchinzelTenQuadratics) (L : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ L < nValue k ∧ 15564170478624768000 ∣ nValue k+1 ∧
      (∀ i, (primeValue k i).Prime) ∧ (nValue k).descFactorial 5 ∣ (nValue k).centralBinom := by
  obtain ⟨k,kb,hp⟩ := h (fun i ↦ form i.1 i.2)
    (fun i ↦ ⟨(arithmetic i.1 i.2).1,(arithmetic i.1 i.2).2.1,all_irreducible i.1 i.2⟩)
    (fun p inst ↦ by
      let _ : Fact p.Prime := inst
      obtain ⟨z,hz⟩ := all_admissible p
      exact ⟨z,fun i ↦ hz i.1 i.2⟩) (L+1)
  have hk : 1 ≤ k := by omega
  have dv := endpoint_progression (k:ℤ)
  rw [← cast_nValue hk] at dv
  change (15564170478624768000:ℤ) ∣ (nValue k:ℤ)+1 at dv
  exact ⟨k,hk,lt_trans (by omega : L<k) (parameter_lt_endpoint hk),by exact_mod_cast dv,hp,five_window hk hp⟩

end FiveOffsets
