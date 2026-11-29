import Mathlib

/-! Exact counts in aligned blocks for finite unions of divisibility conditions. -/
namespace DivisorClassCounts
open Finset
abbrev Row := ℕ × ℕ
abbrev Rows := List Row

/-- Modulus zero denotes a condition that never holds. -/
abbrev Divides (d x : ℕ) := d≠0 ∧ d∣x
abbrev Sat (r : Row) (x : ℕ) := Divides r.1 x ∧ ¬Divides r.2 x

def fire (rs : Rows) (x : ℕ) : Bool := rs.any (fun r ↦ decide (Sat r x))
def count (P : ℕ → Bool) (N : ℕ) := Nat.count (fun x ↦ P x=true) N
def Block (rs : Rows) (m c : ℕ) : Prop := ∀ k, count (fire rs) (k*m)=k*c

def emptyRow (r : Row) := decide (r.1=0 ∨ (r.2≠0 ∧ r.2∣r.1))
def containsRow (s r : Row) := decide (s.1≠0 ∧ s.1∣r.1 ∧ (s.2=0 ∨ (r.2≠0 ∧ r.2∣s.2)))
def included (rs ss : Rows) := rs.all (fun r ↦ emptyRow r || ss.any (fun s ↦ containsRow s r))
def equivalent (rs ss : Rows) := included rs ss && included ss rs

private theorem included_sound {rs ss : Rows} (ok : included rs ss=true) {x : ℕ}
    (hit : fire rs x=true) : fire ss x=true := by
  obtain ⟨r,hr,sat⟩ := List.any_eq_true.mp hit
  have yes : Sat r x := of_decide_eq_true sat
  have cases := List.all_eq_true.mp ok r hr
  simp only [Bool.or_eq_true] at cases
  rcases cases with dead|covers
  · rcases (of_decide_eq_true dead : r.1=0 ∨ (r.2≠0 ∧ r.2∣r.1)) with zero|⟨nz,dv⟩
    · exact (yes.1.1 zero).elim
    · exact (yes.2 ⟨nz,dv.trans yes.1.2⟩).elim
  · obtain ⟨s,mem,ok'⟩ := List.any_eq_true.mp covers
    obtain ⟨nz,dv,off⟩ := (of_decide_eq_true ok' :
      s.1≠0 ∧ s.1∣r.1 ∧ (s.2=0 ∨ (r.2≠0 ∧ r.2∣s.2)))
    apply List.any_eq_true.mpr
    refine ⟨s,mem,decide_eq_true ⟨⟨nz,dv.trans yes.1.2⟩,?_⟩⟩
    intro bad
    rcases off with z|⟨ne,f⟩
    · exact bad.1 z
    · exact yes.2 ⟨ne,f.trans bad.2⟩

theorem equivalent_sound {rs ss : Rows} (ok : equivalent rs ss=true) (x : ℕ) : fire rs x=fire ss x := by
  simp only [equivalent,Bool.and_eq_true] at ok
  obtain ⟨a,b⟩ := ok
  exact Bool.eq_iff_iff.mpr ⟨included_sound a,included_sound b⟩

def on (p d : ℕ) := if p∣d then d/p else d
def off (p d : ℕ) := if p∣d then 0 else d
def mapRows (f : ℕ → ℕ) (rs : Rows) : Rows := rs.map (fun r ↦ (f r.1,f r.2))

private theorem divisor_on {p : ℕ} (hp : Nat.Prime p) (d x : ℕ) :
    Divides (on p d) x ↔ Divides d (p*x) := by
  by_cases dv : p∣d
  · obtain ⟨j,rfl⟩ := dv
    simp [on,Divides,hp.ne_zero,Nat.mul_dvd_mul_iff_left hp.pos]
  · have cop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr dv).symm
    simp only [on,if_neg dv,Divides]
    exact and_congr_right (fun _ ↦ ⟨fun h ↦ dvd_mul_of_dvd_right h _,cop.dvd_of_dvd_mul_left⟩)

private theorem divisor_off {p x : ℕ} (no : ¬p∣x) (d : ℕ) :
    Divides (off p d) x ↔ Divides d x := by
  by_cases dv : p∣d
  · simp [off,dv,Divides,show ¬d∣x from fun t ↦ no (dv.trans t)]
  · simp [off,dv]

private theorem mapped (f : ℕ → ℕ) (rs : Rows) (x y : ℕ) (correct : ∀ d,Divides (f d) x ↔ Divides d y) :
    fire (mapRows f rs) x=fire rs y := by
  simp only [fire,mapRows,List.any_map,Function.comp_def]
  apply List.any_congr rfl
  intro r
  simp only [Sat,correct]

private theorem multiples (p N : ℕ) (pos : 0<p) (P : ℕ → Bool) :
    count (fun x ↦ decide (p∣x) && P x) (p*N) = count (fun x ↦ P (p*x)) N := by
  let A := (range N).filter (fun x ↦ P (p*x)=true)
  have eq : (range (p*N)).filter (fun x ↦ (decide (p∣x) && P x)=true) = A.image (p*·) := by
    ext x
    constructor
    · intro h
      obtain ⟨lt,yes⟩ := mem_filter.mp h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨dvd,val⟩ := yes
      obtain ⟨j,rfl⟩ := dvd
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp lt)),val⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨lt,val⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp lt) pos),
        by simp [val]⟩
  rw [count,count,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,eq]
  exact card_image_of_injective A (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left pos h)

private theorem exchange (p : ℕ) (P A : ℕ → Bool) (away : ∀ x,¬p∣x → P x=A x) (N : ℕ) :
    count P N+count (fun x ↦ decide (p∣x) && A x) N =
      count A N+count (fun x ↦ decide (p∣x) && P x) N := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    unfold count at ih ⊢
    simp only [Nat.count_succ] at ih ⊢
    by_cases dv : p∣N
    · simp only [decide_eq_true dv,Bool.true_and]; omega
    · simp only [decide_eq_false dv,Bool.false_and,Bool.false_eq_true,if_false,away N dv]; omega

theorem split {rs A B : Rows} {p m c ma ca mb cb t u : ℕ}
    (hp : p.Prime) (away : equivalent (mapRows (off p) rs) A=true)
    (both : equivalent (mapRows (on p) rs) B=true) (stable : equivalent (mapRows (on p) A) A=true)
    (left : Block A ma ca) (right : Block B mb cb)
    (sizes : m=p*(t*ma) ∧ t*ma=u*mb ∧ c+t*ca=p*(t*ca)+u*cb) : Block rs m c := by
  intro k
  obtain ⟨whole,same,weight⟩ := sizes
  have first (x) (h : ¬p∣x) := (mapped _ rs x x (divisor_off h)).symm.trans (equivalent_sound away x)
  have onRs : (fun x ↦ fire rs (p*x))=fire B := funext (fun x ↦
    (mapped _ rs x (p*x) (fun d ↦ divisor_on hp d x)).symm.trans (equivalent_sound both x))
  have onA : (fun x ↦ fire A (p*x))=fire A := funext (fun x ↦
    (mapped _ A x (p*x) (fun d ↦ divisor_on hp d x)).symm.trans (equivalent_sound stable x))
  let N := k*(t*ma)
  have eq := exchange p (fire rs) (fire A) first (p*N)
  rw [multiples _ _ hp.pos,multiples _ _ hp.pos,onA,onRs] at eq
  have aN : count (fire A) N=(k*t)*ca := by dsimp [N]; rw [←Nat.mul_assoc,left]
  have bN : count (fire B) N=(k*u)*cb := by dsimp [N]; rw [same,←Nat.mul_assoc,right]
  have apN : count (fire A) (p*N)=(p*(k*t))*ca := by
    rw [show p*N=(p*(k*t))*ma by dsimp [N]; ring,left]
  have km : k*m=p*N := by rw [whole]; dsimp [N]; ring
  rw [aN,bN,apN] at eq
  rw [km]
  have w := congrArg (k*·) weight
  nlinarith only [eq,w]

theorem none : Block [] 1 0 := by
  intro k
  simp [count,fire]

theorem all : Block [(1,0)] 1 1 := by
  intro k
  simp [count,fire,Sat,Divides]

end DivisorClassCounts
#print axioms DivisorClassCounts.split
