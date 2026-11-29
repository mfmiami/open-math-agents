import SieveCounts

/-!
# Counting the allowed odd residues

Among the surviving odd exponents, reflection i ↦ L−i pairs residue 1
modulo 6 with residue 5 modulo 6. A multiple L of the row modulus
therefore contains equally many of each.
-/

namespace SieveProfiles
open Finset

def goodHalf (r : Row) (L j : ℕ) := (oddWindow r L j).filter (fun i ↦ i%6=1)
def badHalf (r : Row) (L j : ℕ) := (oddWindow r L j).filter (fun i ↦ i%6≠1)
def kept (r : Row) (rs : List Row) (L j : ℕ) := window (r::rs) L j \ badHalf r L j

theorem odd_at {r : Row} {L j i : ℕ} (hi : i∈oddWindow r L j) : Odd (j*L+i) := by
  have pass := (Finset.mem_filter.mp hi).2
  exact Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp (of_decide_eq_true pass).2).1

private theorem reflect_coprime {m L i : ℕ} (div : m∣L) (lt : i≤L) (cop : m.Coprime i) :
    m.Coprime (L-i) := by
  change m.gcd (L-i)=1
  apply Nat.eq_one_of_dvd_one
  have left := Nat.gcd_dvd_left m (L-i)
  have right := Nat.gcd_dvd_right m (L-i)
  rw [←cop.gcd_eq_one]
  exact Nat.dvd_gcd left ((Nat.dvd_sub_iff_right lt (left.trans div)).mp right)

private theorem mirror_mem {r : Row} {L j i : ℕ} (div : 2*modulus r∣L) (three : 3∣modulus r)
    (hi : i∈oddWindow r L j) : i<L ∧ (i%6=1 ∨ i%6=5) ∧ L-i∈oddWindow r L j := by
  obtain ⟨rng,pass⟩ := Finset.mem_filter.mp hi
  have lt := Finset.mem_range.mp rng
  obtain ⟨nz,cop⟩ := of_decide_eq_true pass
  have off := dvd_mul_of_dvd_right div j
  have strip (t : ℕ) : (2*modulus r).Coprime (j*L+t) ↔ (2*modulus r).Coprime t := by
    simp only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_left_right_of_dvd t off]
  have cp := (strip i).mp cop
  have odd := Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.coprime_mul_iff_left.mp cp).1)
  have no3 : ¬3∣i := by
    intro d
    have g := Nat.dvd_gcd (dvd_mul_of_dvd_right three 2) d
    exact Nat.prime_three.not_dvd_one (cp.gcd_eq_one ▸ g)
  refine ⟨lt,by omega,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  exact decide_eq_true ⟨nz,(strip _).mpr (reflect_coprime div lt.le cp)⟩

theorem half_cards (r : Row) (rs : List Row) (L j : ℕ) (ok : aligned (r::rs) L=true)
    (div : 2*modulus r∣L) (three : 3∣modulus r) (six : 6∣L) :
    (goodHalf r L j).card=oddQuota r L/2 ∧ (badHalf r L j).card=oddQuota r L/2 := by
  have equal : (goodHalf r L j).card=(badHalf r L j).card := by
    apply Finset.card_bij' (fun i _ ↦ L-i) (fun i _ ↦ L-i)
    · intro i hi
      obtain ⟨mem,one⟩ := Finset.mem_filter.mp hi
      obtain ⟨lt,_,mirror⟩ := mirror_mem div three mem
      exact Finset.mem_filter.mpr ⟨mirror,by omega⟩
    · intro i hi
      obtain ⟨mem,notOne⟩ := Finset.mem_filter.mp hi
      obtain ⟨lt,alternatives,mirror⟩ := mirror_mem div three mem
      exact Finset.mem_filter.mpr ⟨mirror,by omega⟩
    · intro i hi; have := (mirror_mem div three (Finset.mem_filter.mp hi).1).1; omega
    · intro i hi; have := (mirror_mem div three (Finset.mem_filter.mp hi).1).1; omega
  have both := Finset.card_filter_add_card_filter_not (s:=oddWindow r L j) (fun i ↦ i%6=1)
  change (goodHalf r L j).card+(badHalf r L j).card=(oddWindow r L j).card at both
  rw [oddWindow_card r rs L j ok] at both
  constructor <;> omega

theorem good_sub_kept (r : Row) (rs : List Row) (L j : ℕ) : goodHalf r L j ⊆ kept r rs L j := by
  intro i hi
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_sdiff.mpr ⟨oddWindow_sub r rs L j mem,fun bad ↦ (Finset.mem_filter.mp bad).2 eq⟩

theorem kept_card (r : Row) (rs : List Row) (L j : ℕ) (ok : aligned (r::rs) L=true)
    (div : 2*modulus r∣L) (three : 3∣modulus r) (six : 6∣L) :
    (kept r rs L j).card=quota (r::rs) L-oddQuota r L/2 := by
  have sub : badHalf r L j ⊆ window (r::rs) L j :=
    (Finset.filter_subset _ _).trans (oddWindow_sub r rs L j)
  rw [kept,Finset.card_sdiff_of_subset sub,window_card _ _ _ ok,(half_cards r rs L j ok div three six).2]

theorem mem_kept {r : Row} {rs : List Row} {L j i : ℕ} (six : 6∣L) (lt : i<L)
    (pass : passes (r::rs) (j*L+i)=true) (odd : Odd (j*L+i) → (j*L+i)%6=1) : i∈kept r rs L j := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,pass⟩,?_⟩
  intro bad
  obtain ⟨mem,neq⟩ := Finset.mem_filter.mp bad
  have eq := odd (odd_at mem)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right six j),Nat.zero_add,Nat.mod_mod] at eq
  exact neq eq

end SieveProfiles
#print axioms SieveProfiles.half_cards
