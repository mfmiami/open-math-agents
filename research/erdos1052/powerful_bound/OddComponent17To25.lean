import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 17 to 25. -/
namespace OddComponent17To25
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict17 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 131073 262144 1 S) : r∈([3,43691] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,43691] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=43691) (V:=65536) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43691 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=10923) (V:=16384) (g:=174764) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule17_3 : Tree := (.force 43691 (.force 11 (.force 331 (.force 83 (.force 7 (.branch 6 17 [(5,(.branch 5 29 [(13,(.clash 7)),(17,(.branch 4 35 [(19,(.branch 2 33 [(23,.parity),(29,(.clash 5)),(31,.parity)])),(23,(.branch 1 14 [])),(29,(.branch 3 38 [(31,.parity),(37,(.clash 19))])),(31,.parity)])),(19,(.branch 3 25 [(23,(.branch 0 3 []))])),(23,(.branch 2 16 []))])),(13,(.clash 7))]))))))
private theorem rule17_3_ok : check 10 3 9 131073 262144 1 0 rule17_3=true := by decide +kernel

private def branch0 : Tree := .branch 11 56 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 6 36 [])),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3))]

private def branch1 : Tree := .branch 12 44 [
  (11,(.clash 3)),(13,branch0),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,(.branch 7 29 [])),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11))]

private def branch2 : Tree := .branch 15 37 [
  (5,(.clash 3)),(7,branch1),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 10 27 []))]

private def rule17_43691 : Tree := (.force 3 branch2)
private theorem rule17_43691_ok : check 5 43691 1908903481 131073 262144 1 0 rule17_43691=true := by decide +kernel

theorem bound17 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 131073 262144 1 S) : 2^17*r^b≤200000000 := by
  have cases := restrict17 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule17_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43691) big) rule17_43691_ok).elim

private theorem restrict18 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 262145 524288 1 S) : r∈([3,5,7,13,37] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,37] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=157287) (V:=262144) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=52429) (V:=65536) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=28231) (V:=32768) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=4033) (V:=4096) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 37 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=2071) (V:=2048) (g:=74) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  exact st4.high (by decide) (by decide +kernel)

private def rule18_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 37 (.force 19 (.clash 5))))))
private theorem rule18_3_ok : check 6 3 9 262145 524288 1 0 rule18_3=true := by decide +kernel

private def branch3 : Tree := .branch 1 224 [
  (163,.high),(167,.high),(173,.high),(179,.high),
  (181,.high),(191,.high),(193,.high),(197,.high),
  (199,.high),(211,.parity),(223,.parity)]

private def branch4 : Tree := .branch 2 185 [
  (83,.high),(89,.high),(97,(.clash 7)),(101,(.clash 3)),
  (103,.parity),(107,(.clash 3)),(113,(.clash 3)),(127,.parity),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 7)),(149,(.clash 3)),
  (151,.parity),(157,branch3),(163,(.clash 41)),(167,.parity),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7))]

private def branch5 : Tree := .branch 6 256 [
  (17,.high),(23,.high),(29,.high),(31,.high),
  (41,.high),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,branch4),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (113,(.clash 3)),(127,.parity),(131,(.clash 3)),(137,(.clash 3)),
  (139,(.clash 7)),(149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),
  (163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),
  (181,(.clash 7)),(191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),
  (199,(.branch 3 163 [])),(211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),
  (229,(.clash 23)),(233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),
  (251,(.clash 3))]

private def rule18_5 : Tree := (.force 13 (.force 7 (.force 37 (.force 19 (.force 109 (.force 11 (.force 3 branch5)))))))
private theorem rule18_5_ok : check 11 5 3125 262145 524288 1 0 rule18_5=true := by decide +kernel

private def rule18_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 37 (.force 19 (.clash 5))))))
private theorem rule18_7_ok : check 6 7 49 262145 524288 1 0 rule18_7=true := by decide +kernel

private def rule18_13 : Tree := (.force 5 (.force 3 (.force 37 (.force 19 (.clash 5)))))
private theorem rule18_13_ok : check 5 13 169 262145 524288 1 0 rule18_13=true := by decide +kernel

private def rule18_37 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 109 (.clash 5))))))
private theorem rule18_37_ok : check 6 37 1369 262145 524288 1 0 rule18_37=true := by decide +kernel

theorem bound18 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 262145 524288 1 S) : 2^18*r^b≤200000000 := by
  have cases := restrict18 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule18_3_ok).elim
  · by_cases enough : 5≤b
    · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) enough) rule18_5_ok).elim
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : b≤4))).trans (by decide +kernel)
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule18_7_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule18_13_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 37) big) rule18_37_ok).elim

private theorem restrict19 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 524289 1048576 1 S) : r∈([3,43691,174763] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,43691,174763] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=174763) (V:=262144) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 174763 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=43691) (V:=65536) (g:=699052) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43691 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=10923) (V:=16384) (g:=174764) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule19_3 : Tree := (.force 174763 (.force 43691 (.force 11 (.force 331 (.force 83 (.force 7 (.branch 6 17 [(5,(.branch 5 29 [(13,(.clash 7)),(17,(.branch 4 35 [(19,(.branch 2 33 [(23,.parity),(29,(.clash 5)),(31,.parity)])),(23,(.branch 1 14 [])),(29,(.branch 3 38 [(31,.parity),(37,(.clash 19))])),(31,.parity)])),(19,(.branch 3 25 [(23,(.branch 0 3 []))])),(23,(.branch 2 16 []))])),(13,(.clash 7))])))))))
private theorem rule19_3_ok : check 11 3 9 524289 1048576 1 0 rule19_3=true := by decide +kernel

private def branch6 : Tree := .branch 11 56 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 6 36 [])),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3))]

private def branch7 : Tree := .branch 12 44 [
  (11,(.clash 3)),(13,branch6),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,(.branch 7 29 [])),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11))]

private def branch8 : Tree := .branch 15 37 [
  (5,(.clash 3)),(7,branch7),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 10 27 []))]

private def rule19_43691 : Tree := (.force 3 (.force 174763 branch8))
private theorem rule19_43691_ok : check 6 43691 1908903481 524289 1048576 1 0 rule19_43691=true := by decide +kernel

private def branch9 : Tree := .branch 13 66 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 8 48 [(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3))])),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31))]

private def branch10 : Tree := .branch 14 51 [
  (11,(.clash 3)),(13,branch9),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,(.branch 9 37 [])),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3))]

private def branch11 : Tree := .branch 17 42 [
  (5,(.clash 3)),(7,branch10),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 12 32 [])),(37,(.clash 19)),(41,(.clash 3))]

private def rule19_174763 : Tree := (.force 3 branch11)
private theorem rule19_174763_ok : check 6 174763 30542106169 524289 1048576 1 0 rule19_174763=true := by decide +kernel

theorem bound19 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 524289 1048576 1 S) : 2^19*r^b≤200000000 := by
  have cases := restrict19 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule19_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43691) big) rule19_43691_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 174763) big) rule19_174763_ok).elim

private theorem restrict20 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1048577 2097152 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=555129) (V:=1048576) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=185043) (V:=262144) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule20_3 : Tree := (.force 17 (.force 61681 (.force 30841 (.force 7 (.force 2203 (.force 19 (.force 5 (.force 29 (.clash 5)))))))))
private theorem rule20_3_ok : check 9 3 9 1048577 2097152 1 0 rule20_3=true := by decide +kernel

private def rule20_17 : Tree := (.force 61681 (.force 30841 (.force 7 (.force 2203 (.force 19 (.force 5 (.force 3 (.force 29 (.clash 3)))))))))
private theorem rule20_17_ok : check 9 17 289 1048577 2097152 1 0 rule20_17=true := by decide +kernel

theorem bound20 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1048577 2097152 1 S) : 2^20*r^b≤200000000 := by
  have cases := restrict20 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule20_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule20_17_ok).elim

private theorem restrict21 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2097153 4194304 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=699051) (V:=1048576) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def branch12 : Tree := .branch 5 52 [
  (19,(.clash 5)),(23,(.branch 2 38 [(29,(.clash 5)),(31,.parity),(37,(.clash 19))])),(29,(.clash 5)),(31,(.branch 0 3 [])),
  (37,(.clash 19)),(41,(.clash 7)),(47,(.branch 1 13 []))]

private def branch13 : Tree := .branch 6 35 [
  (13,branch12),(19,(.clash 5)),(23,(.branch 3 24 [])),(29,(.clash 5)),
  (31,(.branch 1 7 []))]

private def branch14 : Tree := .branch 9 30 [
  (7,branch13),(13,(.clash 7)),(19,(.clash 5)),(23,(.branch 6 23 [])),
  (29,(.clash 5))]

private def rule21_3 : Tree := (.force 43 (.force 11 (.force 5419 (.force 5 (.force 271 (.force 17 branch14))))))
private theorem rule21_3_ok : check 11 3 27 2097153 4194304 1 0 rule21_3=true := by decide +kernel

theorem bound21 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2097153 4194304 1 S) : 2^21*r^b≤200000000 := by
  have cases := restrict21 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · by_cases enough : 3≤b
    · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) enough) rule21_3_ok).elim
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b≤2))).trans (by decide +kernel)

private theorem restrict22 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4194305 8388608 1 S) : r∈([3,5,199,397] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,199,397] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2516583) (V:=4194304) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=838861) (V:=1048576) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 397 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=420487) (V:=524288) (g:=794) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 199 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=52825) (V:=65536) (g:=1592) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule22_3 : Tree := (.force 5 (.force 397 (.force 199 (.clash 5))))
private theorem rule22_3_ok : check 4 3 9 4194305 8388608 1 0 rule22_3=true := by decide +kernel

private def branch15 : Tree := .branch 5 63 [
  (13,(.clash 7)),(17,(.clash 3)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 0 3 [])),(37,(.clash 19)),(41,(.clash 3)),(43,(.branch 3 53 [(47,.parity)])),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31))]

private def branch16 : Tree := .branch 7 42 [
  (11,branch15),(13,(.clash 7)),(17,(.clash 3)),(23,(.branch 4 32 [(29,(.clash 3)),(31,.parity)])),
  (29,(.branch 6 45 [(31,(.branch 1 10 [])),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11))])),(31,(.branch 2 15 [])),(37,(.clash 19)),(41,(.clash 7))]

private def rule22_5 : Tree := (.force 397 (.force 199 (.force 2113 (.force 7 (.force 151 (.force 19 (.branch 9 20 [(3,branch16),(11,(.clash 3)),(13,(.clash 7)),(17,(.clash 3))])))))))
private theorem rule22_5_ok : check 11 5 25 4194305 8388608 1 0 rule22_5=true := by decide +kernel

private def rule22_199 : Tree := (.force 5 (.force 3 (.force 397 (.force 2113 (.force 7 (.force 151 (.force 19 (.clash 5))))))))
private theorem rule22_199_ok : check 8 199 39601 4194305 8388608 1 0 rule22_199=true := by decide +kernel

private def rule22_397 : Tree := (.force 5 (.force 3 (.force 2113 (.force 7 (.force 151 (.force 19 (.clash 5)))))))
private theorem rule22_397_ok : check 7 397 157609 4194305 8388608 1 0 rule22_397=true := by decide +kernel

theorem bound22 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4194305 8388608 1 S) : 2^22*r^b≤200000000 := by
  have cases := restrict22 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule22_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule22_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 199) big) rule22_199_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 397) big) rule22_397_ok).elim

private theorem restrict23 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 8388609 16777216 1 S) : r∈([3,2796203] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,2796203] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2796203) (V:=4194304) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 2796203 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=699051) (V:=1048576) (g:=11184812) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def branch17 : Tree := .branch 5 52 [
  (19,(.clash 5)),(23,(.branch 2 38 [(29,(.clash 5)),(31,.parity),(37,(.clash 19))])),(29,(.clash 5)),(31,(.branch 0 3 [])),
  (37,(.clash 19)),(41,(.clash 7)),(47,(.branch 1 13 []))]

private def branch18 : Tree := .branch 6 35 [
  (13,branch17),(19,(.clash 5)),(23,(.branch 3 24 [])),(29,(.clash 5)),
  (31,(.branch 1 7 []))]

private def branch19 : Tree := .branch 9 30 [
  (7,branch18),(13,(.clash 7)),(19,(.clash 5)),(23,(.branch 6 23 [])),
  (29,(.clash 5))]

private def rule23_3 : Tree := (.force 2796203 (.force 43 (.force 11 (.force 5419 (.force 5 (.force 271 (.force 17 branch19)))))))
private theorem rule23_3_ok : check 12 3 27 8388609 16777216 1 0 rule23_3=true := by decide +kernel

private def branch20 : Tree := .branch 12 72 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,(.branch 11 73 [(67,(.clash 17)),(71,(.clash 3))])),(67,(.clash 17)),
  (71,(.clash 3))]

private def branch21 : Tree := .branch 17 86 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch20),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3))]

private def branch22 : Tree := .branch 13 54 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3))]

private def branch23 : Tree := .branch 18 66 [
  (11,(.clash 3)),(13,branch21),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch22),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31))]

private def branch24 : Tree := .branch 21 52 [
  (5,(.clash 3)),(7,branch23),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 16 43 [(37,(.clash 19)),(41,(.clash 3))])),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3))]

private def rule23_2796203 : Tree := (.force 3 branch24)
private theorem rule23_2796203_ok : check 7 2796203 7818751217209 8388609 16777216 1 0 rule23_2796203=true := by decide +kernel

theorem bound23 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 8388609 16777216 1 S) : 2^23*r^b≤200000000 := by
  have cases := restrict23 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · by_cases enough : 3≤b
    · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) enough) rule23_3_ok).elim
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b≤2))).trans (by decide +kernel)
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2796203) big) rule23_2796203_ok).elim

private theorem restrict24 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 16777217 33554432 1 S) : r∈([7,97] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([7,97] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 97 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=8475089) (V:=16777216) (g:=194) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1210727) (V:=2097152) (g:=56) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule24_7 : Tree := (.force 97 (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3))))))
private theorem rule24_7_ok : check 6 7 49 16777217 33554432 1 0 rule24_7=true := by decide +kernel

private def rule24_97 : Tree := (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3)))))
private theorem rule24_97_ok : check 5 97 9409 16777217 33554432 1 0 rule24_97=true := by decide +kernel

theorem bound24 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 16777217 33554432 1 S) : 2^24*r^b≤200000000 := by
  have cases := restrict24 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule24_7_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 97) big) rule24_97_ok).elim

private theorem restrict25 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 33554433 67108864 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11184811) (V:=16777216) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3050403) (V:=4194304) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule25_3 : Tree := (.force 11 (.force 251 (.force 7 (.force 4051 (.force 1013 (.force 13 (.clash 7)))))))
private theorem rule25_3_ok : check 7 3 9 33554433 67108864 1 0 rule25_3=true := by decide +kernel

private def rule25_11 : Tree := (.force 3 (.force 251 (.clash 3)))
private theorem rule25_11_ok : check 3 11 121 33554433 67108864 1 0 rule25_11=true := by decide +kernel

theorem bound25 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 33554433 67108864 1 S) : 2^25*r^b≤200000000 := by
  have cases := restrict25 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule25_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule25_11_ok).elim

end OddComponent17To25

#print axioms OddComponent17To25.bound17
#print axioms OddComponent17To25.bound18
#print axioms OddComponent17To25.bound19
#print axioms OddComponent17To25.bound20
#print axioms OddComponent17To25.bound21
#print axioms OddComponent17To25.bound22
#print axioms OddComponent17To25.bound23
#print axioms OddComponent17To25.bound24
#print axioms OddComponent17To25.bound25
