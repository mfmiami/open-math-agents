import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 41 to 50. -/
namespace OddComponent41To50
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict41 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2199023255553 4398046511104 1 S) : r∈([3,83] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,83] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=733007751851) (V:=1099511627776) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 83 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=185459792637) (V:=274877906944) (g:=332) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule41_3 : Tree := (.force 83 (.force 7 (.force 8831418697 (.force 23 (.force 761 (.force 127 (.force 252283 (.force 59 (.force 5 (.force 1069 (.clash 5)))))))))))
private theorem rule41_3_ok : checkWith HighOddComponentPrimes.test 11 3 9 2199023255553 4398046511104 1 0 rule41_3=true := by decide +kernel

private def rule41_83 : Tree := (.force 3 (.force 8831418697 (.force 23 (.clash 3))))
private theorem rule41_83_ok : checkWith HighOddComponentPrimes.test 4 83 6889 2199023255553 4398046511104 1 0 rule41_83=true := by decide +kernel

theorem bound41 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2199023255553 4398046511104 1 S) : 2^41*r^b≤200000000 := by
  have cases := restrict41 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule41_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 83) big) rule41_83_ok).elim

private theorem restrict42 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4398046511105 8796093022208 1 S) : r∈([3,5,7,13,29] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,29] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2638827906663) (V:=4398046511104) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=879609302221) (V:=1099511627776) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=473635778119) (V:=549755813888) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=67662254017) (V:=68719476736) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 29 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=34997717595) (V:=34359738368) (g:=58) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  exact st4.high (by decide) (by decide +kernel)

private def rule42_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 29 (.clash 5)))))
private theorem rule42_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 4398046511105 8796093022208 1 0 rule42_3=true := by decide +kernel

private def rule42_5 : Tree := (.force 13 (.force 7 (.force 29 (.force 3 (.force 113 (.clash 3))))))
private theorem rule42_5_ok : checkWith HighOddComponentPrimes.test 6 5 25 4398046511105 8796093022208 1 0 rule42_5=true := by decide +kernel

private def rule42_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 29 (.clash 3)))))
private theorem rule42_7_ok : checkWith HighOddComponentPrimes.test 5 7 49 4398046511105 8796093022208 1 0 rule42_7=true := by decide +kernel

private def rule42_13 : Tree := (.force 5 (.force 3 (.force 29 (.clash 3))))
private theorem rule42_13_ok : checkWith HighOddComponentPrimes.test 4 13 169 4398046511105 8796093022208 1 0 rule42_13=true := by decide +kernel

private def rule42_29 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 113 (.clash 3))))))
private theorem rule42_29_ok : checkWith HighOddComponentPrimes.test 6 29 841 4398046511105 8796093022208 1 0 rule42_29=true := by decide +kernel

theorem bound42 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4398046511105 8796093022208 1 S) : 2^42*r^b≤200000000 := by
  have cases := restrict42 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule42_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule42_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule42_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule42_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 29) big) rule42_29_ok).elim

private theorem restrict43 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 8796093022209 17592186044416 1 S) : r∈([3,83,2932031007403] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,83,2932031007403] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2932031007403) (V:=4398046511104) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 2932031007403 := HighOddComponentPrimes.prime2932031007403
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=733007751851) (V:=1099511627776) (g:=11728124029612) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 83 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=185459792637) (V:=274877906944) (g:=332) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule43_3 : Tree := (.force 2932031007403 (.force 83 (.force 7 (.force 8831418697 (.force 23 (.force 761 (.force 127 (.force 252283 (.force 59 (.force 5 (.force 1069 (.clash 5))))))))))))
private theorem rule43_3_ok : checkWith HighOddComponentPrimes.test 12 3 9 8796093022209 17592186044416 1 0 rule43_3=true := by decide +kernel

private def rule43_83 : Tree := (.force 3 (.force 2932031007403 (.force 8831418697 (.force 23 (.clash 3)))))
private theorem rule43_83_ok : checkWith HighOddComponentPrimes.test 5 83 6889 8796093022209 17592186044416 1 0 rule43_83=true := by decide +kernel

private def branch0 : Tree := .branch 21 159 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79))]

private def branch1 : Tree := .branch 28 200 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch0),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5))]

private def branch2 : Tree := .branch 24 169 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3))]

private def branch3 : Tree := .branch 31 207 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch1),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch2),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5))]

private def branch4 : Tree := .branch 29 185 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,(.branch 22 148 [(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5))])),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7))]

private def branch5 : Tree := .branch 25 158 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79))]

private def branch6 : Tree := .branch 32 193 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch3),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,branch4),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch5),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3))]

private def branch7 : Tree := .branch 34 181 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,(.branch 27 150 [(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3))])),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3))]

private def branch8 : Tree := .branch 30 158 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79))]

private def branch9 : Tree := .branch 37 187 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch6),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch7),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch8),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7))]

private def branch10 : Tree := .branch 32 143 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,(.branch 25 116 [])),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5))]

private def branch11 : Tree := .branch 33 137 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch10),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,(.branch 26 112 [])),
  (131,(.clash 3))]

private def branch12 : Tree := .branch 38 140 [
  (11,(.clash 3)),(13,branch9),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch11),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,(.branch 31 117 [])),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5))]

private def branch13 : Tree := .branch 35 98 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7))]

private def branch14 : Tree := .branch 36 96 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch13),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3))]

private def branch15 : Tree := .branch 41 101 [
  (5,(.clash 3)),(7,branch12),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch14),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7))]

private def rule43_2932031007403 : Tree := (.force 3 branch15)
private theorem rule43_2932031007403_ok : checkWith HighOddComponentPrimes.test 9 2932031007403 8596805828372651040804409 8796093022209 17592186044416 1 0 rule43_2932031007403=true := by decide +kernel

theorem bound43 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 8796093022209 17592186044416 1 S) : 2^43*r^b≤200000000 := by
  have cases := restrict43 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule43_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 83) big) rule43_83_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2932031007403) big) rule43_2932031007403_ok).elim

private theorem restrict44 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 17592186044417 35184372088832 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=9313510258809) (V:=17592186044416) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3104503419603) (V:=4398046511104) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule44_3 : Tree := (.force 17 (.force 353 (.force 59 (.force 5 (.force 2931542417 (.force 7 (.force 23 (.force 367 (.clash 23)))))))))
private theorem rule44_3_ok : checkWith HighOddComponentPrimes.test 9 3 9 17592186044417 35184372088832 1 0 rule44_3=true := by decide +kernel

private def rule44_17 : Tree := (.force 353 (.force 3 (.force 59 (.clash 3))))
private theorem rule44_17_ok : checkWith HighOddComponentPrimes.test 4 17 289 17592186044417 35184372088832 1 0 rule44_17=true := by decide +kernel

theorem bound44 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 17592186044417 35184372088832 1 S) : 2^44*r^b≤200000000 := by
  have cases := restrict44 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule44_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule44_17_ok).elim

private theorem restrict45 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 35184372088833 70368744177664 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11728124029611) (V:=17592186044416) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule45_3 : Tree := (.force 11 (.force 19 (.force 5 (.force 331 (.force 83 (.force 7 (.force 18837001 (.force 139 (.clash 5)))))))))
private theorem rule45_3_ok : checkWith HighOddComponentPrimes.test 9 3 9 35184372088833 70368744177664 1 0 rule45_3=true := by decide +kernel

theorem bound45 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 35184372088833 70368744177664 1 S) : 2^45*r^b≤200000000 := by
  have cases := restrict45 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule45_3_ok).elim

private theorem restrict46 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 70368744177665 140737488355328 1 S) : r∈([3,5,139,277] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,139,277] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=42221246506599) (V:=70368744177664) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=14073748835533) (V:=17592186044416) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 277 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=7062278296531) (V:=8796093022208) (g:=554) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 139 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1778271513515) (V:=2199023255552) (g:=556) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule46_3 : Tree := (.force 5 (.force 277 (.force 139 (.clash 5))))
private theorem rule46_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 70368744177665 140737488355328 1 0 rule46_3=true := by decide +kernel

private def rule46_5 : Tree := (.force 277 (.force 139 (.force 7 (.force 1013 (.force 3 (.force 13 (.clash 7)))))))
private theorem rule46_5_ok : checkWith HighOddComponentPrimes.test 7 5 25 70368744177665 140737488355328 1 0 rule46_5=true := by decide +kernel

private def rule46_139 : Tree := (.force 5 (.force 3 (.force 277 (.force 1013 (.clash 3)))))
private theorem rule46_139_ok : checkWith HighOddComponentPrimes.test 5 139 19321 70368744177665 140737488355328 1 0 rule46_139=true := by decide +kernel

private def rule46_277 : Tree := (.force 5 (.force 3 (.force 1013 (.clash 3))))
private theorem rule46_277_ok : checkWith HighOddComponentPrimes.test 4 277 76729 70368744177665 140737488355328 1 0 rule46_277=true := by decide +kernel

theorem bound46 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 70368744177665 140737488355328 1 S) : 2^46*r^b≤200000000 := by
  have cases := restrict46 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule46_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule46_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 139) big) rule46_139_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 277) big) rule46_277_ok).elim

private theorem restrict47 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 140737488355329 281474976710656 1 S) : r∈([3,71,283] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,71,283] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=46912496118443) (V:=70368744177664) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 283 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=11769566163991) (V:=17592186044416) (g:=1132) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 71 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1491916837689) (V:=2199023255552) (g:=568) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule47_3 : Tree := (.force 283 (.force 71 (.force 165768537521 (.force 7 (.clash 7)))))
private theorem rule47_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 140737488355329 281474976710656 1 0 rule47_3=true := by decide +kernel

private def rule47_71 : Tree := (.force 3 (.force 283 (.force 165768537521 (.clash 3))))
private theorem rule47_71_ok : checkWith HighOddComponentPrimes.test 4 71 5041 140737488355329 281474976710656 1 0 rule47_71=true := by decide +kernel

private def rule47_283 : Tree := (.force 3 (.force 165768537521 (.clash 3)))
private theorem rule47_283_ok : checkWith HighOddComponentPrimes.test 3 283 80089 140737488355329 281474976710656 1 0 rule47_283=true := by decide +kernel

theorem bound47 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 140737488355329 281474976710656 1 S) : 2^47*r^b≤200000000 := by
  have cases := restrict47 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule47_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 71) big) rule47_71_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 283) big) rule47_283_ok).elim

private theorem restrict48 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 281474976710657 562949953421312 1 S) : r∈([7,97,193] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([7,97,193] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 193 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=141466698139553) (V:=281474976710656) (g:=386) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 97 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=71462558854001) (V:=140737488355328) (g:=194) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=10208936979143) (V:=17592186044416) (g:=56) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule48_7 : Tree := (.force 193 (.force 97 (.force 65537 (.force 3 (.clash 3)))))
private theorem rule48_7_ok : checkWith HighOddComponentPrimes.test 5 7 49 281474976710657 562949953421312 1 0 rule48_7=true := by decide +kernel

private def rule48_97 : Tree := (.force 193 (.force 65537 (.force 3 (.clash 3))))
private theorem rule48_97_ok : checkWith HighOddComponentPrimes.test 4 97 9409 281474976710657 562949953421312 1 0 rule48_97=true := by decide +kernel

private def rule48_193 : Tree := (.force 65537 (.force 3 (.clash 3)))
private theorem rule48_193_ok : checkWith HighOddComponentPrimes.test 3 193 37249 281474976710657 562949953421312 1 0 rule48_193=true := by decide +kernel

theorem bound48 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 281474976710657 562949953421312 1 S) : 2^48*r^b≤200000000 := by
  have cases := restrict48 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule48_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 97) big) rule48_97_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 193) big) rule48_193_ok).elim

private theorem restrict49 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 562949953421313 1125899906842624 1 S) : r∈([3,11,43] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=187649984473771) (V:=281474976710656) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=48003484400267) (V:=70368744177664) (g:=172) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=13091859381891) (V:=17592186044416) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule49_3 : Tree := (.force 43 (.force 11 (.force 4363953127297 (.force 19 (.force 5 (.clash 19))))))
private theorem rule49_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 562949953421313 1125899906842624 1 0 rule49_3=true := by decide +kernel

private def rule49_11 : Tree := (.force 3 (.force 43 (.force 4363953127297 (.force 19 (.force 5 (.clash 3))))))
private theorem rule49_11_ok : checkWith HighOddComponentPrimes.test 6 11 121 562949953421313 1125899906842624 1 0 rule49_11=true := by decide +kernel

private def rule49_43 : Tree := (.force 3 (.force 4363953127297 (.force 19 (.force 5 (.clash 3)))))
private theorem rule49_43_ok : checkWith HighOddComponentPrimes.test 5 43 1849 562949953421313 1125899906842624 1 0 rule49_43=true := by decide +kernel

theorem bound49 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 562949953421313 1125899906842624 1 S) : 2^49*r^b≤200000000 := by
  have cases := restrict49 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule49_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule49_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule49_43_ok).elim

private theorem restrict50 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1125899906842625 2251799813685248 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=675539944105575) (V:=1125899906842624) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=225179981368525) (V:=281474976710656) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule50_3 : Tree := (.force 5 (.clash 5))
private theorem rule50_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 1125899906842625 2251799813685248 1 0 rule50_3=true := by decide +kernel

private def rule50_5 : Tree := (.force 41 (.force 3 (.force 7 (.force 101 (.clash 3)))))
private theorem rule50_5_ok : checkWith HighOddComponentPrimes.test 5 5 25 1125899906842625 2251799813685248 1 0 rule50_5=true := by decide +kernel

theorem bound50 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1125899906842625 2251799813685248 1 S) : 2^50*r^b≤200000000 := by
  have cases := restrict50 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule50_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule50_5_ok).elim

end OddComponent41To50

#print axioms OddComponent41To50.bound41
#print axioms OddComponent41To50.bound42
#print axioms OddComponent41To50.bound43
#print axioms OddComponent41To50.bound44
#print axioms OddComponent41To50.bound45
#print axioms OddComponent41To50.bound46
#print axioms OddComponent41To50.bound47
#print axioms OddComponent41To50.bound48
#print axioms OddComponent41To50.bound49
#print axioms OddComponent41To50.bound50
