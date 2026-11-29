import DensityModuli

/-!
# Disjoint sets of forbidden primes

Outside the prime divisors of any given positive D we can find a modulus
whose prime divisors are all 5 modulo 6 and whose totient ratio is as
small as desired. Iterating gives any finite number of pairwise coprime
such moduli.
-/

namespace ForbiddenPrimeModuli
open Finset DensityModuli

def Pure (w : ℕ) := ∀ p, Nat.Prime p → p∣w → p%6=5

private theorem chain (m : ℕ) (pos : 0 < m) (six : 6∣m) (k : ℕ) :
    ∃ w, 0 < w ∧ m.Coprime w ∧ Pure w ∧ ratio m+(k:ℝ)/2 ≤ ratio (m*w) := by
  induction k with
  | zero => exact ⟨1,by decide,by simp,fun p pr h ↦ (pr.not_dvd_one h).elim,by simp⟩
  | succ k ih =>
    obtain ⟨w,wp,cop,pure,low⟩ := ih
    let u:=m*w
    let c:=∏ p∈fresh u,p
    have sixu : 6∣u := dvd_mul_of_dvd_left six _
    have rise := step (Nat.mul_pos pos wp) ((by decide : 3∣6).trans sixu)
    have cp : 0 < c := Finset.prod_pos (fun p hp ↦ (mem_filter.mp hp).2.1.pos)
    have cres (p : ℕ) (pr : Nat.Prime p) (dvd : p∣c) : p%6=5 ∧ ¬p∣u := by
      obtain ⟨q,hq,pq⟩ := (pr.prime.dvd_finsetProd_iff _).mp dvd
      obtain ⟨qp,res,newp⟩ := (mem_filter.mp hq).2
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pr qp).mp pq
      have ne : p≠2 := fun e ↦ newp (e ▸ (by decide : 2∣6).trans sixu)
      have odd := Nat.odd_iff.mp (pr.odd_of_ne_two ne)
      exact ⟨by omega,newp⟩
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

theorem small (D : ℕ) (pos : 0 < D) {δ : ℝ} (dp : 0 < δ) (ds : δ < 1) :
    ∃ w, 1 < w ∧ w.Coprime D ∧ Pure w ∧ (w.totient:ℝ)/w < δ := by
  let m:=6*D
  have mp : 0 < m := Nat.mul_pos (by decide) pos
  have mr : 0 < ratio m := div_pos (by exact_mod_cast mp) (by exact_mod_cast Nat.totient_pos.mpr mp)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*ratio m/δ)
  obtain ⟨w,wp,cop,pure,low⟩ := chain m mp (dvd_mul_right _ _) k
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
  exact ⟨w,by omega,cop.symm.coprime_dvd_right (dvd_mul_left _ _),pure,frac⟩

theorem pack (k : ℕ) {δ : ℝ} (dp : 0 < δ) (ds : δ < 1) :
    ∃ T : Finset ℕ, T.card=k ∧
      (∀ m∈T, 1 < m ∧ Pure m ∧ (m.totient:ℝ)/m < δ) ∧
      ∀ m∈T, ∀ j∈T, m≠j → m.Coprime j := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨T,size,good,pair⟩ := ih
    let D:=∏ m∈T,m
    have pos : 0 < D := Finset.prod_pos (fun m hm ↦ by have := (good m hm).1; omega)
    obtain ⟨w,wp,cp,pure,frac⟩ := small D pos dp ds
    have fresh (m : ℕ) (hm : m∈T) : w.Coprime m :=
      cp.coprime_dvd_right (dvd_prod_of_mem (fun p : ℕ ↦ p) hm)
    have absent : w∉T := by
      intro hw
      have g := (fresh w hw).gcd_eq_one
      rw [Nat.gcd_self] at g
      omega
    refine ⟨insert w T,by simp [absent,size],?_,?_⟩
    · intro m hm
      rcases mem_insert.mp hm with rfl|h
      · exact ⟨wp,pure,frac⟩
      · exact good m h
    · intro m hm j hj diff
      rcases mem_insert.mp hm with rfl|h
      · exact fresh j ((mem_insert.mp hj).resolve_left diff.symm)
      · rcases mem_insert.mp hj with rfl|hj
        · exact (fresh m h).symm
        · exact pair m h j hj diff

end ForbiddenPrimeModuli
#print axioms ForbiddenPrimeModuli.pack
