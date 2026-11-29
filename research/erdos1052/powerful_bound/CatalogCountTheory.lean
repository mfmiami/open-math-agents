import DivisorClassCounts
import RepeatedExponentCatalog

/-! Transfer exact block counts to the published square thresholds and all translated intervals. -/
namespace CatalogCountTheory
open DivisorClassCounts RepeatedPrimeTraces Filter Topology

def thresholdRows (k : ℕ) : List Entry → Rows
  | [] => []
  | (d,s)::rs => if k ≤ s then (d,2*d)::thresholdRows k rs else thresholdRows k rs

private theorem odd_multiple {a d : ℕ} (dp : 0 < d) : a%(2*d)=d ↔ Sat (d,2*d) a := by
  change _ ↔ (d ≠ 0 ∧ d ∣ a) ∧ ¬(2*d ≠ 0 ∧ 2*d ∣ a)
  constructor
  · intro rem
    have eq := Nat.div_add_mod a (2*d)
    rw [rem] at eq
    refine ⟨⟨dp.ne',⟨2*(a/(2*d))+1,?_⟩⟩,?_⟩
    · calc a = 2*d*(a/(2*d))+d := eq.symm
           _ = _ := by ring
    · intro dv
      have zero := Nat.mod_eq_zero_of_dvd dv.2
      omega
  · rintro ⟨⟨_,j,rfl⟩,no⟩
    have neq : ¬2 ∣ j := fun hit ↦ no ⟨by positivity,by
      rw [Nat.mul_comm 2 d]; exact Nat.mul_dvd_mul_left d hit⟩
    rw [Nat.mul_comm 2 d,Nat.mul_mod_mul_left,show j%2=1 by omega,Nat.mul_one]

private theorem threshold_correct (xs : List Entry) (positive : xs.all (fun r ↦ decide (0 < r.1))=true)
    {k : ℕ} (pk : 0 < k) (a : ℕ) :
    fire (thresholdRows k xs) a=decide (k ≤ score xs a) := by
  induction xs with
  | nil => simp [fire,thresholdRows,score,pk.ne']
  | cons x xs ih =>
    obtain ⟨d,s⟩ := x
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at positive
    have tail := ih positive.2
    by_cases ks : k ≤ s
    · simp only [thresholdRows,if_pos ks,fire,List.any_cons]
      change (decide (Sat (d,2*d) a) || fire (thresholdRows k xs) a)=_
      rw [tail]
      by_cases rem : a%(2*d)=d
      · simp [score,rem,(odd_multiple positive.1).mp rem,ks]
      · simp [score,rem,mt (odd_multiple positive.1).mpr rem]
    · rw [thresholdRows,if_neg ks,tail]
      simp only [score]
      split <;> simp [ks]

def indicator (k a : ℕ) := decide (k ≤ score RepeatedExponentCatalog.entries a)
def covered (k S N : ℕ) := count (fun i ↦ indicator k (S+i)) N

def fits (rs : Rows) (m : ℕ) := rs.all (fun r ↦ decide ((r.1=0 ∨ r.1 ∣ m) ∧ (r.2=0 ∨ r.2 ∣ m)))

private theorem periodic {rs : Rows} {m : ℕ} (ok : fits rs m=true) : Function.Periodic (fire rs) m := by
  intro x
  have term (d : ℕ) (good : d=0 ∨ d ∣ m) : Divides d (x+m) ↔ Divides d x := by
    rcases good with rfl|dv
    · simp [Divides]
    · exact and_congr_right (fun _ ↦ (Nat.dvd_add_iff_left dv).symm)
  apply Bool.eq_iff_iff.mpr
  simp only [fire,List.any_eq_true,decide_eq_true_eq]
  have both (r) (mem : r∈rs) : Sat r (x+m) ↔ Sat r x := by
    have good := of_decide_eq_true (List.all_eq_true.mp ok r mem)
    exact and_congr (term _ good.1) (not_congr (term _ good.2))
  constructor
  · rintro ⟨r,hr,h⟩; exact ⟨r,hr,(both r hr).mp h⟩
  · rintro ⟨r,hr,h⟩; exact ⟨r,hr,(both r hr).mpr h⟩

/-- Every interval of length j periods contains exactly j times the stated number of hits. -/
structure ExactCoverage (k m c : ℕ) : Prop where
  positive : 0 < m
  blocks : ∀ S j, covered k S (j*m)=j*c

theorem indicator_eq {k : ℕ} {rs : Rows} (pk : 0 < k)
    (eq : equivalent (thresholdRows k RepeatedExponentCatalog.entries) rs=true) (x : ℕ) :
    indicator k x = fire rs x := by
  have positive : RepeatedExponentCatalog.entries.all (fun r ↦ decide (0 < r.1))=true := by decide +kernel
  exact (threshold_correct _ positive pk x).symm.trans (equivalent_sound eq x)

theorem transfer {k m c : ℕ} {rs : Rows} (pk : 0 < k) (pos : 0 < m)
    (eq : equivalent (thresholdRows k RepeatedExponentCatalog.entries) rs=true)
    (moduli : fits rs m=true) (block : Block rs m c) : ExactCoverage k m c := by
  refine ⟨pos,?_⟩
  intro S j
  have per : Function.Periodic (fire rs) (j*m) := by
    simpa only [Nat.cast_id] using (periodic moduli).nat_mul j
  have back : (fun x ↦ fire rs (j*m+x))=fire rs := by
    funext x; rw [Nat.add_comm (j*m),per x]
  have shift := congrArg (fun f : ℕ → Bool ↦ count f S) back
  have both := congrArg (Nat.count (fun x ↦ fire rs x=true)) (Nat.add_comm S (j*m))
  rw [Nat.count_add,Nat.count_add (p:=fun x ↦ fire rs x=true) (j*m) S] at both
  change count (fire rs) S + count (fun x ↦ fire rs (S+x)) (j*m) =
    count (fire rs) (j*m) + count (fun x ↦ fire rs (j*m+x)) S at both
  change count (fun x ↦ fire rs (j*m+x)) S = count (fire rs) S at shift
  have aligned := block j
  unfold covered
  simp only [indicator_eq pk eq]
  omega

theorem discrepancy {k m c : ℕ} (exactCount : ExactCoverage k m c) (S N : ℕ) (positive : 0 < N) :
    |(covered k S N:ℝ)/N-(c:ℝ)/m| ≤ (c:ℝ)/N := by
  let j := N/m
  have a : j*m ≤ N := Nat.div_mul_le_self _ _
  have b : N ≤ (j+1)*m := by
    have eq := Nat.div_add_mod' N m
    have lt := Nat.mod_lt N exactCount.positive
    change N ≤ (N/m+1)*m; rw [Nat.succ_mul]; omega
  have monotone' : Monotone (covered k S) := Nat.count_monotone _
  have l := monotone' a
  have u := monotone' b
  rw [exactCount.blocks] at l u
  have one : m*(covered k S N) ≤ N*c+m*c := by
    calc _ ≤ m*((j+1)*c) := Nat.mul_le_mul_left _ u
         _ = (j*m)*c+m*c := by ring
         _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right c a) _
  have two : N*c ≤ m*(covered k S N)+m*c := by
    calc _ ≤ ((j+1)*m)*c := Nat.mul_le_mul_right _ b
         _ = m*(j*c)+m*c := by ring
         _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _
  have one' : (m:ℝ)*covered k S N ≤ (N:ℝ)*c+m*c := by exact_mod_cast one
  have two' : (N:ℝ)*c ≤ (m:ℝ)*covered k S N+m*c := by exact_mod_cast two
  have np : (0:ℝ) < N := by exact_mod_cast positive
  have mp : (0:ℝ) < m := by exact_mod_cast exactCount.positive
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem limit {k m c : ℕ} (proof : ExactCoverage k m c) (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered k (start N) N:ℝ)/N) atTop (𝓝 ((c:ℝ)/m)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ dist_nonneg)) _ (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ))
  filter_upwards [eventually_ge_atTop 1] with N hn
  simpa only [Real.dist_eq] using discrepancy proof (start N) N hn

end CatalogCountTheory
#print axioms CatalogCountTheory.transfer
#print axioms CatalogCountTheory.discrepancy
#print axioms CatalogCountTheory.limit
