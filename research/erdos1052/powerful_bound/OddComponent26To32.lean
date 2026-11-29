import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 26 to 32. -/
namespace OddComponent26To32
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict26 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 67108865 134217728 1 S) : r∈([3,5,53] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,53] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=40265319) (V:=67108864) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13421773) (V:=16777216) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 53 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=6837507) (V:=8388608) (g:=106) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule26_3 : Tree := (.force 5 (.force 53 (.force 157 (.force 79 (.clash 5)))))
private theorem rule26_3_ok : check 5 3 9 67108865 134217728 1 0 rule26_3=true := by decide +kernel

private def rule26_5 : Tree := (.force 53 (.force 3 (.clash 3)))
private theorem rule26_5_ok : check 3 5 25 67108865 134217728 1 0 rule26_5=true := by decide +kernel

private def rule26_53 : Tree := (.force 5 (.force 3 (.force 157 (.force 79 (.clash 5)))))
private theorem rule26_53_ok : check 5 53 2809 67108865 134217728 1 0 rule26_53=true := by decide +kernel

theorem bound26 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 67108865 134217728 1 S) : 2^26*r^b≤200000000 := by
  have cases := restrict26 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule26_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule26_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 53) big) rule26_53_ok).elim

private theorem restrict27 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 134217729 268435456 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=44739243) (V:=67108864) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule27_3 : Tree := (.force 19 (.force 5 (.force 87211 (.force 21803 (.force 23 (.force 79 (.clash 5)))))))
private theorem rule27_3_ok : check 7 3 9 134217729 268435456 1 0 rule27_3=true := by decide +kernel

theorem bound27 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 134217729 268435456 1 S) : 2^27*r^b≤200000000 := by
  have cases := restrict27 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule27_3_ok).elim

private theorem restrict28 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 268435457 536870912 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=142112889) (V:=268435456) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=47370963) (V:=67108864) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule28_3 : Tree := (.force 17 (.force 15790321 (.force 1361 (.force 227 (.force 19 (.force 5 (.force 5801 (.force 967 (.force 11 (.clash 11))))))))))
private theorem rule28_3_ok : check 10 3 9 268435457 536870912 1 0 rule28_3=true := by decide +kernel

private def rule28_17 : Tree := (.force 15790321 (.force 1361 (.force 3 (.force 227 (.clash 3)))))
private theorem rule28_17_ok : check 5 17 289 268435457 536870912 1 0 rule28_17=true := by decide +kernel

theorem bound28 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 268435457 536870912 1 S) : 2^28*r^b≤200000000 := by
  have cases := restrict28 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule28_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule28_17_ok).elim

private theorem restrict29 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 536870913 1073741824 1 S) : r∈([3,59] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,59] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=178956971) (V:=268435456) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 59 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=45497535) (V:=67108864) (g:=236) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule29_3 : Tree := (.force 59 (.force 5 (.force 3033169 (.clash 5))))
private theorem rule29_3_ok : check 4 3 9 536870913 1073741824 1 0 rule29_3=true := by decide +kernel

private def rule29_59 : Tree := (.force 3 (.force 3033169 (.force 5 (.clash 3))))
private theorem rule29_59_ok : check 4 59 3481 536870913 1073741824 1 0 rule29_59=true := by decide +kernel

theorem bound29 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 536870913 1073741824 1 S) : 2^29*r^b≤200000000 := by
  have cases := restrict29 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule29_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 59) big) rule29_59_ok).elim

private theorem restrict30 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1073741825 2147483648 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=644245095) (V:=1073741824) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=214748365) (V:=268435456) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule30_3 : Tree := (.force 5 (.clash 5))
private theorem rule30_3_ok : check 2 3 9 1073741825 2147483648 1 0 rule30_3=true := by decide +kernel

private def rule30_5 : Tree := (.force 13 (.force 7 (.force 41 (.force 3 (.clash 7)))))
private theorem rule30_5_ok : check 5 5 25 1073741825 2147483648 1 0 rule30_5=true := by decide +kernel

theorem bound30 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1073741825 2147483648 1 S) : 2^30*r^b≤200000000 := by
  have cases := restrict30 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule30_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule30_5_ok).elim

private theorem restrict31 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2147483649 4294967296 1 S) : r∈([3,59,715827883] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,59,715827883] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=715827883) (V:=1073741824) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 715827883 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=178956971) (V:=268435456) (g:=2863311532) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 59 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=45497535) (V:=67108864) (g:=236) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule31_3 : Tree := (.force 715827883 (.force 59 (.force 5 (.force 3033169 (.clash 5)))))
private theorem rule31_3_ok : check 5 3 9 2147483649 4294967296 1 0 rule31_3=true := by decide +kernel

private def rule31_59 : Tree := (.force 3 (.force 715827883 (.force 3033169 (.force 5 (.clash 3)))))
private theorem rule31_59_ok : check 5 59 3481 2147483649 4294967296 1 0 rule31_59=true := by decide +kernel

private def branch0 : Tree := .branch 19 127 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.branch 16 114 [(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3))])),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3))]

private def branch1 : Tree := .branch 20 120 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch0),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.branch 17 109 [(107,(.clash 3))])),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3))]

private def branch2 : Tree := .branch 25 126 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch1),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.branch 22 117 [(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3))])),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3))]

private def branch3 : Tree := .branch 20 89 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3))]

private def branch4 : Tree := .branch 21 87 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch3),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3))]

private def branch5 : Tree := .branch 26 96 [
  (11,(.clash 3)),(13,branch2),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch4),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3))]

private def branch6 : Tree := .branch 24 64 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,(.branch 23 64 []))]

private def branch7 : Tree := .branch 29 72 [
  (5,(.clash 3)),(7,branch5),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch6),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3))]

private def rule31_715827883 : Tree := (.force 3 branch7)
private theorem rule31_715827883_ok : check 8 715827883 512409558080261689 2147483649 4294967296 1 0 rule31_715827883=true := by decide +kernel

theorem bound31 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2147483649 4294967296 1 S) : 2^31*r^b≤200000000 := by
  have cases := restrict31 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule31_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 59) big) rule31_59_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 715827883) big) rule31_715827883_ok).elim

private theorem restrict32 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4294967297 8589934592 1 S) : r∈([3,107,641] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,107,641] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 641 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2150833857) (V:=4294967296) (g:=1282) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=716944619) (V:=1073741824) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 107 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=180911259) (V:=268435456) (g:=428) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule32_3 : Tree := (.force 641 (.force 107 (.force 6700417 (.force 3350209 (.force 5 (.force 335021 (.force 55837 (.force 27919 (.clash 5)))))))))
private theorem rule32_3_ok : check 9 3 9 4294967297 8589934592 1 0 rule32_3=true := by decide +kernel

private def rule32_107 : Tree := (.force 641 (.force 3 (.force 6700417 (.force 3350209 (.force 5 (.clash 3))))))
private theorem rule32_107_ok : check 6 107 11449 4294967297 8589934592 1 0 rule32_107=true := by decide +kernel

private def rule32_641 : Tree := (.force 6700417 (.force 3350209 (.force 5 (.force 3 (.force 335021 (.clash 3))))))
private theorem rule32_641_ok : check 6 641 410881 4294967297 8589934592 1 0 rule32_641=true := by decide +kernel

theorem bound32 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4294967297 8589934592 1 S) : 2^32*r^b≤200000000 := by
  have cases := restrict32 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule32_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 107) big) rule32_107_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 641) big) rule32_641_ok).elim

end OddComponent26To32

#print axioms OddComponent26To32.bound26
#print axioms OddComponent26To32.bound27
#print axioms OddComponent26To32.bound28
#print axioms OddComponent26To32.bound29
#print axioms OddComponent26To32.bound30
#print axioms OddComponent26To32.bound31
#print axioms OddComponent26To32.bound32
