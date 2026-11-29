import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 61 to 70. -/
namespace OddComponent61To70
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict61 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2305843009213693953 4611686018427387904 1 S) : r∈([3,5,7,13,109,2833,768614336404564651] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,109,2833,768614336404564651] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=768614336404564651) (V:=1152921504606846976) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 768614336404564651 := HighOddComponentPrimes.prime768614336404564651
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=192153584101141163) (V:=288230376151711744) (g:=3074457345618258604) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 2833 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=96110705496405587) (V:=144115188075855872) (g:=5666) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=51751918344218393) (V:=72057594037927936) (g:=26) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=7393131192031199) (V:=9007199254740992) (g:=56) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 109 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  have st5 := st4.take (U:=3730479041850605) (V:=4503599627370496) (g:=218) mem5 (by decide) (by decide +kernel) (by decide +kernel)
  have hp6 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem6 := st5.demand hp6 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp6)
  have st6 := st5.take (U:=2238287425110363) (V:=2251799813685248) (g:=10) mem6 (by decide) (by decide +kernel) (by decide +kernel)
  have hp7 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem7 := st6.demand hp7 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp7)
  exact st6.fresh _ mem7 (by decide +kernel)

private def rule61_3 : Tree := (.force 768614336404564651 (.force 2833 (.force 13 (.force 7 (.force 109 (.force 5 (.force 11 (.force 37171 (.force 9293 (.force 1549 (.clash 5)))))))))))
private theorem rule61_3_ok : checkWith HighOddComponentPrimes.test 11 3 9 2305843009213693953 4611686018427387904 1 0 rule61_3=true := by decide +kernel

private def rule61_5 : Tree := (.force 3 (.force 768614336404564651 (.force 2833 (.force 13 (.force 7 (.force 109 (.force 11 (.clash 3))))))))
private theorem rule61_5_ok : checkWith HighOddComponentPrimes.test 8 5 25 2305843009213693953 4611686018427387904 1 0 rule61_5=true := by decide +kernel

private def rule61_7 : Tree := (.force 3 (.force 768614336404564651 (.force 2833 (.force 13 (.force 109 (.force 5 (.clash 3)))))))
private theorem rule61_7_ok : checkWith HighOddComponentPrimes.test 7 7 49 2305843009213693953 4611686018427387904 1 0 rule61_7=true := by decide +kernel

private def rule61_13 : Tree := (.force 3 (.force 768614336404564651 (.force 2833 (.force 109 (.force 5 (.clash 3))))))
private theorem rule61_13_ok : checkWith HighOddComponentPrimes.test 6 13 169 2305843009213693953 4611686018427387904 1 0 rule61_13=true := by decide +kernel

private def rule61_109 : Tree := (.force 3 (.force 768614336404564651 (.force 2833 (.force 13 (.force 7 (.force 37171 (.force 9293 (.clash 3))))))))
private theorem rule61_109_ok : checkWith HighOddComponentPrimes.test 8 109 11881 2305843009213693953 4611686018427387904 1 0 rule61_109=true := by decide +kernel

private def rule61_2833 : Tree := (.force 3 (.force 768614336404564651 (.force 37171 (.force 9293 (.clash 3)))))
private theorem rule61_2833_ok : checkWith HighOddComponentPrimes.test 5 2833 8025889 2305843009213693953 4611686018427387904 1 0 rule61_2833=true := by decide +kernel

private def branch0 : Tree := .branch 39 295 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch1 : Tree := .branch 46 328 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch0),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3))]

private def branch2 : Tree := .branch 42 296 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch3 : Tree := .branch 49 327 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch1),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch2),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3))]

private def branch4 : Tree := .branch 40 269 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3))]

private def branch5 : Tree := .branch 47 300 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch4),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch6 : Tree := .branch 43 272 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17))]

private def branch7 : Tree := .branch 50 301 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch3),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,branch5),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch6),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch8 : Tree := .branch 45 250 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11))]

private def branch9 : Tree := .branch 52 276 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch8),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17))]

private def branch10 : Tree := .branch 48 253 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3))]

private def branch11 : Tree := .branch 55 278 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch7),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch9),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch10),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139))]

private def branch12 : Tree := .branch 43 199 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3))]

private def branch13 : Tree := .branch 50 223 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch12),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53))]

private def branch14 : Tree := .branch 44 189 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13))]

private def branch15 : Tree := .branch 51 212 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch13),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch14),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53))]

private def branch16 : Tree := .branch 49 186 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13))]

private def branch17 : Tree := .branch 56 206 [
  (11,(.clash 3)),(13,branch11),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch15),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,branch16),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.clash 19)),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5))]

private def branch18 : Tree := .branch 53 148 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,(.branch 46 132 [(131,(.clash 3))])),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5))]

private def branch19 : Tree := .branch 54 144 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch18),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,(.branch 47 128 [])),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5))]

private def branch20 : Tree := .branch 59 146 [
  (5,(.clash 3)),(7,branch17),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch19),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,(.branch 52 131 [])),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5))]

private def rule61_768614336404564651 : Tree := (.force 3 branch20)
private theorem rule61_768614336404564651_ok : checkWith HighOddComponentPrimes.test 9 768614336404564651 590767998126629277358546028838751801 2305843009213693953 4611686018427387904 1 0 rule61_768614336404564651=true := by decide +kernel

theorem bound61 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2305843009213693953 4611686018427387904 1 S) : 2^61*r^b≤200000000 := by
  have cases := restrict61 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule61_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule61_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule61_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule61_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 109) big) rule61_109_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2833) big) rule61_2833_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 768614336404564651) big) rule61_768614336404564651_ok).elim

private theorem restrict62 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4611686018427387905 9223372036854775808 1 S) : r∈([3,5,349,2791,5581] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,349,2791,5581] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2767011611056432743) (V:=4611686018427387904) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=922337203685477581) (V:=1152921504606846976) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5581 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=461251233736994791) (V:=576460752303423488) (g:=11162) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 2791 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=57677062190688349) (V:=72057594037927936) (g:=22328) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 349 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=28921162989600175) (V:=36028797018963968) (g:=698) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule62_3 : Tree := (.force 5 (.force 5581 (.force 2791 (.force 349 (.clash 5)))))
private theorem rule62_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 4611686018427387905 9223372036854775808 1 0 rule62_3=true := by decide +kernel

private def rule62_5 : Tree := (.force 5581 (.force 2791 (.force 349 (.force 7 (.force 8681 (.force 3 (.force 1447 (.force 181 (.clash 7)))))))))
private theorem rule62_5_ok : checkWith HighOddComponentPrimes.test 9 5 25 4611686018427387905 9223372036854775808 1 0 rule62_5=true := by decide +kernel

private def rule62_349 : Tree := (.force 5 (.force 3 (.force 5581 (.force 2791 (.force 8681 (.clash 3))))))
private theorem rule62_349_ok : checkWith HighOddComponentPrimes.test 6 349 121801 4611686018427387905 9223372036854775808 1 0 rule62_349=true := by decide +kernel

private def rule62_2791 : Tree := (.force 5 (.force 3 (.force 5581 (.force 8681 (.clash 3)))))
private theorem rule62_2791_ok : checkWith HighOddComponentPrimes.test 5 2791 7789681 4611686018427387905 9223372036854775808 1 0 rule62_2791=true := by decide +kernel

private def rule62_5581 : Tree := (.force 5 (.force 3 (.force 8681 (.clash 3))))
private theorem rule62_5581_ok : checkWith HighOddComponentPrimes.test 4 5581 31147561 4611686018427387905 9223372036854775808 1 0 rule62_5581=true := by decide +kernel

theorem bound62 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4611686018427387905 9223372036854775808 1 S) : 2^62*r^b≤200000000 := by
  have cases := restrict62 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule62_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule62_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 349) big) rule62_349_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2791) big) rule62_2791_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5581) big) rule62_5581_ok).elim

private theorem restrict63 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9223372036854775809 18446744073709551616 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3074457345618258603) (V:=4611686018427387904) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule63_3 : Tree := (.force 19 (.force 5 (.force 43 (.force 11 (.force 5419 (.clash 5))))))
private theorem rule63_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 9223372036854775809 18446744073709551616 1 0 rule63_3=true := by decide +kernel

theorem bound63 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9223372036854775809 18446744073709551616 1 S) : 2^63*r^b≤200000000 := by
  have cases := restrict63 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule63_3_ok).elim

private theorem restrict64 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 18446744073709551617 36893488147419103232 1 S) : r∈([3,5,13709,137089,274177] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,13709,137089,274177] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 274177 := HighOddComponentPrimes.prime274177
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=9223405677065431169) (V:=18446744073709551616) (g:=548354) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 137089 := HighOddComponentPrimes.prime137089
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=4611736478743370945) (V:=9223372036854775808) (g:=274178) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=2767041887246022567) (V:=4611686018427387904) (g:=10) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=922347295748674189) (V:=1152921504606846976) (g:=12) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 13709 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=461207288084992455) (V:=576460752303423488) (g:=27418) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule64_3 : Tree := (.force 274177 (.force 137089 (.force 5 (.force 13709 (.clash 5)))))
private theorem rule64_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 18446744073709551617 36893488147419103232 1 0 rule64_3=true := by decide +kernel

private def rule64_5 : Tree := (.force 274177 (.force 137089 (.force 13709 (.force 3 (.force 457 (.force 229 (.force 23 (.clash 3))))))))
private theorem rule64_5_ok : checkWith HighOddComponentPrimes.test 8 5 25 18446744073709551617 36893488147419103232 1 0 rule64_5=true := by decide +kernel

private def rule64_13709 : Tree := (.force 274177 (.force 137089 (.force 5 (.force 3 (.force 67280421310721 (.clash 3))))))
private theorem rule64_13709_ok : checkWith HighOddComponentPrimes.test 6 13709 187936681 18446744073709551617 36893488147419103232 1 0 rule64_13709=true := by decide +kernel

private def rule64_137089 : Tree := (.force 274177 (.force 67280421310721 (.force 3 (.clash 3))))
private theorem rule64_137089_ok : checkWith HighOddComponentPrimes.test 4 137089 18793393921 18446744073709551617 36893488147419103232 1 0 rule64_137089=true := by decide +kernel

private def rule64_274177 : Tree := (.force 67280421310721 (.force 3 (.clash 3)))
private theorem rule64_274177_ok : checkWith HighOddComponentPrimes.test 3 274177 75173027329 18446744073709551617 36893488147419103232 1 0 rule64_274177=true := by decide +kernel

theorem bound64 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 18446744073709551617 36893488147419103232 1 S) : 2^64*r^b≤200000000 := by
  have cases := restrict64 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule64_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule64_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13709) big) rule64_13709_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 137089) big) rule64_137089_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 274177) big) rule64_274177_ok).elim

private theorem restrict65 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 36893488147419103233 73786976294838206464 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=12297829382473034411) (V:=18446744073709551616) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3353953467947191203) (V:=4611686018427387904) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule65_3 : Tree := (.force 11 (.force 131 (.clash 11)))
private theorem rule65_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 36893488147419103233 73786976294838206464 1 0 rule65_3=true := by decide +kernel

private def rule65_11 : Tree := (.force 3 (.force 131 (.clash 3)))
private theorem rule65_11_ok : checkWith HighOddComponentPrimes.test 3 11 121 36893488147419103233 73786976294838206464 1 0 rule65_11=true := by decide +kernel

theorem bound65 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 36893488147419103233 73786976294838206464 1 S) : 2^65*r^b≤200000000 := by
  have cases := restrict65 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule65_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule65_11_ok).elim

private theorem restrict66 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 73786976294838206465 147573952589676412928 1 S) : r∈([3,5,7,13,199,397] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,199,397] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=44272185776902923879) (V:=73786976294838206464) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=14757395258967641293) (V:=18446744073709551616) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=7946289754828729927) (V:=9223372036854775808) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1135184250689818561) (V:=1152921504606846976) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 397 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=569021828431420387) (V:=576460752303423488) (g:=794) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 199 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  have st5 := st4.take (U:=71485154325555325) (V:=72057594037927936) (g:=1592) mem5 (by decide) (by decide +kernel) (by decide +kernel)
  have hp6 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem6 := st5.demand hp6 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp6)
  exact st5.fresh _ mem6 (by decide +kernel)

private def rule66_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 397 (.force 199 (.clash 5))))))
private theorem rule66_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 73786976294838206465 147573952589676412928 1 0 rule66_3=true := by decide +kernel

private def rule66_5 : Tree := (.force 13 (.force 7 (.force 397 (.force 199 (.force 2113 (.clash 7))))))
private theorem rule66_5_ok : checkWith HighOddComponentPrimes.test 6 5 25 73786976294838206465 147573952589676412928 1 0 rule66_5=true := by decide +kernel

private def rule66_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 397 (.force 199 (.clash 5))))))
private theorem rule66_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 73786976294838206465 147573952589676412928 1 0 rule66_7=true := by decide +kernel

private def rule66_13 : Tree := (.force 5 (.force 3 (.force 397 (.force 199 (.clash 5)))))
private theorem rule66_13_ok : checkWith HighOddComponentPrimes.test 5 13 169 73786976294838206465 147573952589676412928 1 0 rule66_13=true := by decide +kernel

private def rule66_199 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 397 (.force 2113 (.clash 7)))))))
private theorem rule66_199_ok : checkWith HighOddComponentPrimes.test 7 199 39601 73786976294838206465 147573952589676412928 1 0 rule66_199=true := by decide +kernel

private def rule66_397 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 2113 (.clash 7))))))
private theorem rule66_397_ok : checkWith HighOddComponentPrimes.test 6 397 157609 73786976294838206465 147573952589676412928 1 0 rule66_397=true := by decide +kernel

theorem bound66 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 73786976294838206465 147573952589676412928 1 S) : 2^66*r^b≤200000000 := by
  have cases := restrict66 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule66_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule66_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule66_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule66_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 199) big) rule66_199_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 397) big) rule66_397_ok).elim

private theorem restrict67 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 147573952589676412929 295147905179352825856 1 S) : r∈([3,7,13,281833,7327657] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,7,13,281833,7327657] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=49191317529892137643) (V:=73786976294838206464) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 7327657 := HighOddComponentPrimes.prime7327657
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=24595662121497660271) (V:=36893488147419103232) (g:=14655314) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=13243818065421817069) (V:=18446744073709551616) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1891974009345973867) (V:=2305843009213693952) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 281833 := HighOddComponentPrimes.prime281833
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=945990361224578383) (V:=1152921504606846976) (g:=563666) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule67_3 : Tree := (.force 7327657 (.force 13 (.force 7 (.force 281833 (.clash 7)))))
private theorem rule67_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 147573952589676412929 295147905179352825856 1 0 rule67_3=true := by decide +kernel

private def rule67_7 : Tree := (.force 3 (.force 7327657 (.force 13 (.force 281833 (.force 41 (.clash 3))))))
private theorem rule67_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 147573952589676412929 295147905179352825856 1 0 rule67_7=true := by decide +kernel

private def rule67_13 : Tree := (.force 3 (.force 7327657 (.force 281833 (.force 7 (.force 41 (.clash 3))))))
private theorem rule67_13_ok : checkWith HighOddComponentPrimes.test 6 13 169 147573952589676412929 295147905179352825856 1 0 rule67_13=true := by decide +kernel

private def rule67_281833 : Tree := (.force 3 (.force 7327657 (.force 13 (.force 7 (.force 6713103182899 (.force 5 (.clash 3)))))))
private theorem rule67_281833_ok : checkWith HighOddComponentPrimes.test 7 281833 79429839889 147573952589676412929 295147905179352825856 1 0 rule67_281833=true := by decide +kernel

private def rule67_7327657 : Tree := (.force 3 (.force 6713103182899 (.force 5 (.clash 3))))
private theorem rule67_7327657_ok : checkWith HighOddComponentPrimes.test 4 7327657 53694557109649 147573952589676412929 295147905179352825856 1 0 rule67_7327657=true := by decide +kernel

theorem bound67 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 147573952589676412929 295147905179352825856 1 S) : 2^67*r^b≤200000000 := by
  have cases := restrict67 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule67_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule67_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule67_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 281833) big) rule67_281833_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7327657) big) rule67_7327657_ok).elim

private theorem restrict68 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 295147905179352825857 590295810358705651712 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=156254773330245613689) (V:=295147905179352825856) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=52084924443415204563) (V:=73786976294838206464) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule68_3 : Tree := (.force 17 (.clash 17))
private theorem rule68_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 295147905179352825857 590295810358705651712 1 0 rule68_3=true := by decide +kernel

private def rule68_17 : Tree := (.force 354689 (.force 3 (.clash 3)))
private theorem rule68_17_ok : checkWith HighOddComponentPrimes.test 3 17 289 295147905179352825857 590295810358705651712 1 0 rule68_17=true := by decide +kernel

theorem bound68 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 295147905179352825857 590295810358705651712 1 S) : 2^68*r^b≤200000000 := by
  have cases := restrict68 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule68_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule68_17_ok).elim

private theorem restrict69 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 590295810358705651713 1180591620717411303424 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=196765270119568550571) (V:=295147905179352825856) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule69_3 : Tree := (.force 139 (.force 5 (.force 7 (.force 2796203 (.force 43 (.force 11 (.force 5419 (.clash 5))))))))
private theorem rule69_3_ok : checkWith HighOddComponentPrimes.test 8 3 9 590295810358705651713 1180591620717411303424 1 0 rule69_3=true := by decide +kernel

theorem bound69 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 590295810358705651713 1180591620717411303424 1 S) : 2^69*r^b≤200000000 := by
  have cases := restrict69 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule69_3_ok).elim

private theorem restrict70 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1180591620717411303425 2361183241434822606848 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=708354972430446782055) (V:=1180591620717411303424) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=236118324143482260685) (V:=295147905179352825856) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule70_3 : Tree := (.force 5 (.clash 5))
private theorem rule70_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 1180591620717411303425 2361183241434822606848 1 0 rule70_3=true := by decide +kernel

private def rule70_5 : Tree := (.force 29 (.force 3 (.force 41 (.clash 3))))
private theorem rule70_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 1180591620717411303425 2361183241434822606848 1 0 rule70_5=true := by decide +kernel

theorem bound70 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1180591620717411303425 2361183241434822606848 1 S) : 2^70*r^b≤200000000 := by
  have cases := restrict70 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule70_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule70_5_ok).elim

end OddComponent61To70

#print axioms OddComponent61To70.bound61
#print axioms OddComponent61To70.bound62
#print axioms OddComponent61To70.bound63
#print axioms OddComponent61To70.bound64
#print axioms OddComponent61To70.bound65
#print axioms OddComponent61To70.bound66
#print axioms OddComponent61To70.bound67
#print axioms OddComponent61To70.bound68
#print axioms OddComponent61To70.bound69
#print axioms OddComponent61To70.bound70
