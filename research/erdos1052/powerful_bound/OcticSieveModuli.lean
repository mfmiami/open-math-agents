import DensityModuli

/-! Arbitrarily thin coprimality covers using primes in the two cosets
5 and 7 modulo 8, excluding the prime 5 itself. -/

namespace OcticSieveModuli
open Finset DensityModuli

def Bad (n : ℕ) := n%8=5 ∨ n%8=7
instance (n : ℕ) : Decidable (Bad n) := by unfold Bad; infer_instance
def newPrimes (m : ℕ) := (range m).filter (fun p ↦ Nat.Prime p ∧ Bad p ∧ ¬p∣m)
def negative (m : ℕ) := (units m).filter Bad

private theorem has_factor {n : ℕ} (bad : Bad n) : ∃ p, Nat.Prime p ∧ p∣n ∧ Bad p := by
  have prod (l : List ℕ) (avoid : ∀ p∈l, ¬Bad p) : ¬Bad l.prod := by
    induction l with
    | nil => decide
    | cons a l ih =>
      have left := avoid a (by simp)
      have right := ih (fun p hp ↦ avoid p (by simp [hp]))
      unfold Bad at left right ⊢
      rw [List.prod_cons,Nat.mul_mod]
      have r (a : ℕ) (h : ¬(a%8=5 ∨ a%8=7)) :
          a%8=0 ∨ a%8=1 ∨ a%8=2 ∨ a%8=3 ∨ a%8=4 ∨ a%8=6 := by omega
      rcases r a left with h|h|h|h|h|h <;> rcases r l.prod right with g|g|g|g|g|g <;> rw [h,g] <;> decide
  by_contra! fail
  have impossible := prod n.primeFactorsList (fun p mem ↦ fail p (Nat.prime_of_mem_primeFactorsList mem)
    (Nat.dvd_of_mem_primeFactorsList mem))
  have nz : n≠0 := by intro eq; subst n; exact (by decide : ¬Bad 0) bad
  rw [Nat.prod_primeFactorsList nz] at impossible
  exact impossible bad

private theorem half (m : ℕ) (eight : 8∣m) : (negative m).card*2=m.totient := by
  let other := (units m).filter (fun i ↦ ¬Bad i)
  have mirror {i : ℕ} (hi : i∈units m) :
      i < m ∧ m-i∈units m ∧ (Bad (m-i) ↔ ¬Bad i) := by
    obtain ⟨mem,cp⟩ := mem_filter.mp hi
    have lt := mem_range.mp mem
    have odd := Nat.coprime_two_left.mp (cp.coprime_dvd_left ((by decide : 2∣8).trans eight))
    have mod := Nat.odd_iff.mp odd
    refine ⟨lt,mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right lt.le).mpr cp⟩,?_⟩
    unfold Bad; omega
  have equal : (negative m).card=other.card := by
    apply card_bij' (fun i _ ↦ m-i) (fun i _ ↦ m-i)
    · intro i hi
      obtain ⟨mem,bad⟩ := mem_filter.mp hi
      obtain ⟨_,mirror',iff⟩ := mirror mem
      exact mem_filter.mpr ⟨mirror',fun h ↦ iff.mp h bad⟩
    · intro i hi
      obtain ⟨mem,good⟩ := mem_filter.mp hi
      obtain ⟨_,mirror',iff⟩ := mirror mem
      exact mem_filter.mpr ⟨mirror',iff.mpr good⟩
    · intro i hi; have := (mirror (mem_filter.mp hi).1).1; omega
    · intro i hi; have := (mirror (mem_filter.mp hi).1).1; omega
  have all := card_filter_add_card_filter_not (s:=units m) Bad
  change (negative m).card+other.card=m.totient at all
  omega

private theorem reciprocal_sum (m : ℕ) (eight : 8∣m) :
    (m.totient:ℝ)/2 ≤ ∑ p∈newPrimes m, (m:ℝ)/p := by
  let multiples (p : ℕ) := (Icc 1 (m/p)).image (fun j ↦ p*j)
  have sub : negative m ⊆ (newPrimes m).biUnion multiples := by
    intro i hi
    obtain ⟨ui,res⟩ := mem_filter.mp hi
    obtain ⟨rng,cop⟩ := mem_filter.mp ui
    have im := mem_range.mp rng
    obtain ⟨p,prime,div,mod⟩ := has_factor res
    have pi := Nat.le_of_dvd (by rcases res with h|h <;> omega : 0 < i) div
    have newp : ¬p∣m := fun dm ↦ prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dm div)
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),prime,mod,newp⟩,?_⟩
    exact mem_image.mpr ⟨i/p,mem_Icc.mpr ⟨Nat.div_pos pi prime.pos,Nat.div_le_div_right im.le⟩,
      Nat.mul_div_cancel' div⟩
  have bound : (negative m).card ≤ ∑ p∈newPrimes m,m/p :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun p _ ↦
      (card_image_le : (multiples p).card≤(Icc 1 (m/p)).card).trans_eq (by simp))))
  have eq := half m eight
  have re : (m.totient:ℝ)/2=((negative m).card:ℝ) := by
    apply (div_eq_iff (by norm_num : (2:ℝ)≠0)).mpr
    exact_mod_cast eq.symm
  rw [re]
  calc
    _ ≤ ((∑ p∈newPrimes m,m/p : ℕ):ℝ) := by exact_mod_cast bound
    _ = ∑ p∈newPrimes m, ((m/p:ℕ):ℝ) := by simp
    _ ≤ _ := sum_le_sum (fun p _ ↦ Nat.cast_div_le)


private theorem step {m : ℕ} (pos : 0 < m) (eight : 8∣m) :
    ratio m+1/2 ≤ ratio (m*∏ p∈newPrimes m,p) :=
  DensityModuli.gain pos _ (fun _p hp ↦ ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.2⟩)
    (reciprocal_sum m eight)

def Pure (w : ℕ) := ∀ p, Nat.Prime p → p∣w → Bad p ∧ p≠5

private theorem chain (m : ℕ) (pos : 0 < m) (forty : 40∣m) (k : ℕ) :
    ∃ w, 0 < w ∧ m.Coprime w ∧ Pure w ∧ ratio m+(k:ℝ)/2 ≤ ratio (m*w) := by
  induction k with
  | zero => exact ⟨1,by decide,by simp,fun p pr h ↦ (pr.not_dvd_one h).elim,by simp⟩
  | succ k ih =>
    obtain ⟨w,wp,cop,pure,low⟩ := ih
    let u:=m*w
    let c:=∏ p∈newPrimes u,p
    have base : 40∣u := dvd_mul_of_dvd_left forty _
    have rise := step (Nat.mul_pos pos wp) ((by decide : 8∣40).trans base)
    have cp : 0 < c := Finset.prod_pos (fun p hp ↦ (mem_filter.mp hp).2.1.pos)
    have cres (p : ℕ) (pr : Nat.Prime p) (dvd : p∣c) : (Bad p ∧ p≠5) ∧ ¬p∣u := by
      obtain ⟨q,hq,pq⟩ := (pr.prime.dvd_finsetProd_iff _).mp dvd
      obtain ⟨qp,res,newp⟩ := (mem_filter.mp hq).2
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pr qp).mp pq
      exact ⟨⟨res,fun h ↦ newp (h ▸ (by decide : 5∣40).trans base)⟩,newp⟩
    have mc : m.Coprime c := by
      by_contra bad
      obtain ⟨p,pp,pm,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      exact (cres p pp pc).2 (dvd_mul_of_dvd_left pm _)
    refine ⟨w*c,Nat.mul_pos wp cp,Nat.coprime_mul_iff_right.mpr ⟨cop,mc⟩,?_,?_⟩
    · intro p pp div
      rcases pp.dvd_mul.mp div with dw|dc
      · exact pure p pp dw
      · exact (cres p pp dc).1
    · change ratio u+1/2 ≤ ratio (u*c) at rise
      change _ ≤ ratio u at low
      rw [←Nat.mul_assoc]
      change _ ≤ ratio (u*c)
      push_cast
      linarith

theorem small {δ : ℝ} (dp : 0 < δ) (ds : δ < 1) :
    ∃ w, 1 < w ∧ Pure w ∧ (w.totient:ℝ)/w < δ := by
  let m : ℕ := 40
  have mp : 0 < m := by decide
  have mr : 0 < ratio m := div_pos (by exact_mod_cast mp) (by exact_mod_cast Nat.totient_pos.mpr mp)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*ratio m/δ)
  obtain ⟨w,wp,cop,pure,low⟩ := chain m mp (dvd_refl _) k
  have product : ratio (m*w)=ratio m*ratio w := by
    unfold ratio
    rw [Nat.totient_mul cop]
    push_cast
    rw [div_mul_div_comm]
  rw [product] at low
  have h1 : (1/δ)*ratio m < ratio w*ratio m := by
    have eq : (2*ratio m)/δ=2*((1/δ)*ratio m) := by ring
    rw [eq] at hk
    nlinarith only [hk,low,mr]
  have h2 := lt_of_mul_lt_mul_right h1 mr.le
  have wt : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr wp
  have wr : (0:ℝ) < w := by exact_mod_cast wp
  change 1/δ < (w:ℝ)/w.totient at h2
  have a := (div_lt_div_iff₀ dp wt).mp h2
  have frac : (w.totient:ℝ)/w < δ := (div_lt_iff₀ wr).mpr (by linarith)
  have ne : w≠1 := by rintro rfl; norm_num at frac; linarith
  exact ⟨w,by omega,pure,frac⟩

end OcticSieveModuli
#print axioms OcticSieveModuli.small
