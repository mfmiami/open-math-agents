import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 101 to 110. -/
namespace OddComponent101To110
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict101 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2535301200456458802993406410753 5070602400912917605986812821504 1 S) : r∈([3,845100400152152934331135470251] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,845100400152152934331135470251] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=845100400152152934331135470251) (V:=1267650600228229401496703205376) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 845100400152152934331135470251 := HighOddComponentPrimes.prime845100400152152934331135470251
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=211275100038038233582783867563) (V:=316912650057057350374175801344) (g:=3380401600608611737324541881004) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule101_3 : Tree := (.force 845100400152152934331135470251 (.force 19 (.force 5 (.force 67 (.force 17 (.force 683 (.clash 19)))))))
private theorem rule101_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 2535301200456458802993406410753 5070602400912917605986812821504 1 0 rule101_3=true := by decide +kernel

private def branch0 : Tree := .branch 76 583 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17))]

private def branch1 : Tree := .branch 79 597 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,branch0),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3))]

private def branch2 : Tree := .branch 83 601 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3))]

private def branch3 : Tree := .branch 86 614 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch1),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,branch2),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307))]

private def branch4 : Tree := .branch 79 565 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3))]

private def branch5 : Tree := .branch 82 578 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,branch4),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17))]

private def branch6 : Tree := .branch 86 582 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17))]

private def branch7 : Tree := .branch 89 594 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch3),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch5),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 5)),(383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3)),(409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),
  (449,(.clash 3)),(457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),
  (467,(.clash 3)),(479,(.clash 3)),(487,branch6),(491,(.clash 3)),
  (499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),
  (523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),
  (563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),
  (587,(.clash 3)),(593,(.clash 3))]

private def branch8 : Tree := .branch 80 538 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131))]

private def branch9 : Tree := .branch 87 556 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch8),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137))]

private def branch10 : Tree := .branch 83 525 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131))]

private def branch11 : Tree := .branch 90 542 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch7),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,branch9),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch10),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271))]

private def branch12 : Tree := .branch 85 471 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3))]

private def branch13 : Tree := .branch 92 489 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch12),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61))]

private def branch14 : Tree := .branch 88 463 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3))]

private def branch15 : Tree := .branch 95 480 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch11),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch13),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch14),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 5)),(383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3)),(409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),
  (449,(.clash 3)),(457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),
  (467,(.clash 3)),(479,(.clash 3))]

private def branch16 : Tree := .branch 78 369 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23))]

private def branch17 : Tree := .branch 83 384 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch16),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3))]

private def branch18 : Tree := .branch 85 387 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3))]

private def branch19 : Tree := .branch 90 402 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch17),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,branch18),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 11)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 5)),(383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3))]

private def branch20 : Tree := .branch 79 347 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13))]

private def branch21 : Tree := .branch 84 362 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch20),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3))]

private def branch22 : Tree := .branch 86 365 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3))]

private def branch23 : Tree := .branch 91 379 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch19),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch21),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch22),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11))]

private def branch24 : Tree := .branch 84 324 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3))]

private def branch25 : Tree := .branch 89 337 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch24),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83))]

private def branch26 : Tree := .branch 91 340 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13))]

private def branch27 : Tree := .branch 96 353 [
  (11,(.clash 3)),(13,branch15),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch23),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,branch25),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.clash 19)),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),(223,branch26),
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5))]

private def branch28 : Tree := .branch 86 246 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11))]

private def branch29 : Tree := .branch 93 260 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch28),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3))]

private def branch30 : Tree := .branch 87 238 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3))]

private def branch31 : Tree := .branch 94 252 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch29),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch30),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3))]

private def branch32 : Tree := .branch 92 231 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5))]

private def branch33 : Tree := .branch 99 244 [
  (5,(.clash 3)),(7,branch27),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch31),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch32),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11))]

private def rule101_845100400152152934331135470251 : Tree := (.force 3 branch33)
private theorem rule101_845100400152152934331135470251_ok : checkWith HighOddComponentPrimes.test 10 845100400152152934331135470251 714194686337329011351983152152191223609969432526350906003001 2535301200456458802993406410753 5070602400912917605986812821504 1 0 rule101_845100400152152934331135470251=true := by decide +kernel

theorem bound101 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2535301200456458802993406410753 5070602400912917605986812821504 1 S) : 2^101*r^b≤200000000 := by
  have cases := restrict101 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule101_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 845100400152152934331135470251) big) rule101_845100400152152934331135470251_ok).elim

private theorem restrict102 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 5070602400912917605986812821505 10141204801825835211973625643008 1 S) : r∈([3,5,7,13,137] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,137] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3042361440547750563592087692903) (V:=5070602400912917605986812821504) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1014120480182583521197362564301) (V:=1267650600228229401496703205376) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=546064873944468049875502919239) (V:=633825300114114700748351602688) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=78009267706352578553643274177) (V:=79228162514264337593543950336) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 137 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=39289339209768816935776539549) (V:=39614081257132168796771975168) (g:=274) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule102_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 137 (.force 23 (.force 409 (.clash 5)))))))
private theorem rule102_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 5070602400912917605986812821505 10141204801825835211973625643008 1 0 rule102_3=true := by decide +kernel

private def rule102_5 : Tree := (.force 13 (.force 7 (.force 137 (.force 3 (.force 23 (.clash 3))))))
private theorem rule102_5_ok : checkWith HighOddComponentPrimes.test 6 5 25 5070602400912917605986812821505 10141204801825835211973625643008 1 0 rule102_5=true := by decide +kernel

private def rule102_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 137 (.clash 3)))))
private theorem rule102_7_ok : checkWith HighOddComponentPrimes.test 5 7 49 5070602400912917605986812821505 10141204801825835211973625643008 1 0 rule102_7=true := by decide +kernel

private def rule102_13 : Tree := (.force 5 (.force 3 (.force 137 (.clash 3))))
private theorem rule102_13_ok : checkWith HighOddComponentPrimes.test 4 13 169 5070602400912917605986812821505 10141204801825835211973625643008 1 0 rule102_13=true := by decide +kernel

private def rule102_137 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 409 (.clash 5))))))
private theorem rule102_137_ok : checkWith HighOddComponentPrimes.test 6 137 18769 5070602400912917605986812821505 10141204801825835211973625643008 1 0 rule102_137=true := by decide +kernel

theorem bound102 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 5070602400912917605986812821505 10141204801825835211973625643008 1 S) : 2^102*r^b≤200000000 := by
  have cases := restrict102 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule102_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule102_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule102_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule102_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 137) big) rule102_137_ok).elim

private theorem restrict103 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 10141204801825835211973625643009 20282409603651670423947251286016 1 S) : r∈([3,415141630193] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,415141630193] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3380401600608611737324541881003) (V:=5070602400912917605986812821504) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 415141630193 := HighOddComponentPrimes.prime415141630193
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1690200800308377252203156803587) (V:=2535301200456458802993406410752) (g:=830283260386) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule103_3 : Tree := (.force 415141630193 (.force 71 (.force 974510869 (.force 5 (.force 113 (.force 19 (.clash 5)))))))
private theorem rule103_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 10141204801825835211973625643009 20282409603651670423947251286016 1 0 rule103_3=true := by decide +kernel

private def rule103_415141630193 : Tree := (.force 3 (.force 8142767081771726171 (.clash 3)))
private theorem rule103_415141630193_ok : checkWith HighOddComponentPrimes.test 3 415141630193 172342573119301569217249 10141204801825835211973625643009 20282409603651670423947251286016 1 0 rule103_415141630193=true := by decide +kernel

theorem bound103 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 10141204801825835211973625643009 20282409603651670423947251286016 1 S) : 2^103*r^b≤200000000 := by
  have cases := restrict103 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule103_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 415141630193) big) rule103_415141630193_ok).elim

private theorem restrict104 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 20282409603651670423947251286017 40564819207303340847894502572032 1 S) : r∈([3,11,43,257] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,257] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 257 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=10180664742688970757545507454849) (V:=20282409603651670423947251286016) (g:=514) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3393554914229656919181835818283) (V:=5070602400912917605986812821504) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=868118698988982002581399860491) (V:=1267650600228229401496703205376) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=236759645178813273431290871043) (V:=316912650057057350374175801344) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule104_3 : Tree := (.force 257 (.force 43 (.force 11 (.force 78919881726271091143763623681 (.force 39459940863135545571881811841 (.force 19729970431567772785940905921 (.force 9864985215783886392970452961 (.clash 11))))))))
private theorem rule104_3_ok : checkWith HighOddComponentPrimes.test 8 3 9 20282409603651670423947251286017 40564819207303340847894502572032 1 0 rule104_3=true := by decide +kernel

private def rule104_11 : Tree := (.force 257 (.force 3 (.force 43 (.force 78919881726271091143763623681 (.force 39459940863135545571881811841 (.force 19729970431567772785940905921 (.force 9864985215783886392970452961 (.force 18457 (.force 839 (.clash 3))))))))))
private theorem rule104_11_ok : checkWith HighOddComponentPrimes.test 10 11 121 20282409603651670423947251286017 40564819207303340847894502572032 1 0 rule104_11=true := by decide +kernel

private def rule104_43 : Tree := (.force 257 (.force 3 (.force 78919881726271091143763623681 (.force 39459940863135545571881811841 (.force 19729970431567772785940905921 (.force 9864985215783886392970452961 (.force 11 (.clash 3))))))))
private theorem rule104_43_ok : checkWith HighOddComponentPrimes.test 8 43 1849 20282409603651670423947251286017 40564819207303340847894502572032 1 0 rule104_43=true := by decide +kernel

private def rule104_257 : Tree := (.force 78919881726271091143763623681 (.force 39459940863135545571881811841 (.force 19729970431567772785940905921 (.force 9864985215783886392970452961 (.force 11 (.force 3 (.force 18457 (.clash 11))))))))
private theorem rule104_257_ok : checkWith HighOddComponentPrimes.test 8 257 66049 20282409603651670423947251286017 40564819207303340847894502572032 1 0 rule104_257=true := by decide +kernel

theorem bound104 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 20282409603651670423947251286017 40564819207303340847894502572032 1 S) : 2^104*r^b≤200000000 := by
  have cases := restrict104 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule104_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule104_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule104_43_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 257) big) rule104_257_ok).elim

private theorem restrict105 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 40564819207303340847894502572033 81129638414606681695789005144064 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=13521606402434446949298167524011) (V:=20282409603651670423947251286016) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule105_3 : Tree := (.force 11 (.force 43 (.clash 11)))
private theorem rule105_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 40564819207303340847894502572033 81129638414606681695789005144064 1 0 rule105_3=true := by decide +kernel

theorem bound105 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 40564819207303340847894502572033 81129638414606681695789005144064 1 S) : 2^105*r^b≤200000000 := by
  have cases := restrict105 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule105_3_ok).elim

private theorem restrict106 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 81129638414606681695789005144065 162259276829213363391578010288128 1 S) : r∈([3,5,15358129] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,15358129] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=48677783048764009017473403086439) (V:=81129638414606681695789005144064) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=16225927682921336339157801028813) (V:=20282409603651670423947251286016) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 15358129 := HighOddComponentPrimes.prime15358129
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=8112964369712764597514111214805) (V:=10141204801825835211973625643008) (g:=30716258) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule106_3 : Tree := (.force 5 (.force 15358129 (.clash 5)))
private theorem rule106_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 81129638414606681695789005144065 162259276829213363391578010288128 1 0 rule106_3=true := by decide +kernel

private def rule106_5 : Tree := (.force 15358129 (.force 1535813 (.force 3 (.clash 3))))
private theorem rule106_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 81129638414606681695789005144065 162259276829213363391578010288128 1 0 rule106_5=true := by decide +kernel

private def rule106_15358129 : Tree := (.force 5 (.force 3 (.force 586477649 (.clash 3))))
private theorem rule106_15358129_ok : checkWith HighOddComponentPrimes.test 4 15358129 235872126380641 81129638414606681695789005144065 162259276829213363391578010288128 1 0 rule106_15358129=true := by decide +kernel

theorem bound106 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 81129638414606681695789005144065 162259276829213363391578010288128 1 S) : 2^106*r^b≤200000000 := by
  have cases := restrict106 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule106_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule106_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 15358129) big) rule106_15358129_ok).elim

private theorem restrict107 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 162259276829213363391578010288129 324518553658426726783156020576256 1 S) : r∈([3,7,23,643] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,7,23,643] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=54086425609737787797192670096043) (V:=81129638414606681695789005144064) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 643 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13542635339296708919670326415961) (V:=20282409603651670423947251286016) (g:=2572) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1934662191328101274238618059423) (V:=2535301200456458802993406410752) (g:=56) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 23 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=252347242347143644465906703403) (V:=316912650057057350374175801344) (g:=184) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule107_3 : Tree := (.force 643 (.force 7 (.force 23 (.force 84115747449047881488635567801 (.force 13 (.clash 7))))))
private theorem rule107_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 162259276829213363391578010288129 324518553658426726783156020576256 1 0 rule107_3=true := by decide +kernel

private def rule107_7 : Tree := (.force 3 (.force 643 (.force 23 (.clash 3))))
private theorem rule107_7_ok : checkWith HighOddComponentPrimes.test 4 7 49 162259276829213363391578010288129 324518553658426726783156020576256 1 0 rule107_7=true := by decide +kernel

private def rule107_23 : Tree := (.force 3 (.force 643 (.force 7 (.force 84115747449047881488635567801 (.clash 3)))))
private theorem rule107_23_ok : checkWith HighOddComponentPrimes.test 5 23 529 162259276829213363391578010288129 324518553658426726783156020576256 1 0 rule107_23=true := by decide +kernel

private def rule107_643 : Tree := (.force 3 (.force 84115747449047881488635567801 (.clash 3)))
private theorem rule107_643_ok : checkWith HighOddComponentPrimes.test 3 643 413449 162259276829213363391578010288129 324518553658426726783156020576256 1 0 rule107_643=true := by decide +kernel

theorem bound107 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 162259276829213363391578010288129 324518553658426726783156020576256 1 S) : 2^107*r^b≤200000000 := by
  have cases := restrict107 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule107_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule107_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 23) big) rule107_23_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 643) big) rule107_643_ok).elim

private theorem restrict108 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 324518553658426726783156020576257 649037107316853453566312041152512 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=171803940172108267120494363834489) (V:=324518553658426726783156020576256) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=57267980057369422373498121278163) (V:=81129638414606681695789005144064) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule108_3 : Tree := (.force 17 (.force 241 (.force 11 (.clash 11))))
private theorem rule108_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 324518553658426726783156020576257 649037107316853453566312041152512 1 0 rule108_3=true := by decide +kernel

private def rule108_17 : Tree := (.force 241 (.force 11 (.force 3 (.clash 11))))
private theorem rule108_17_ok : checkWith HighOddComponentPrimes.test 4 17 289 324518553658426726783156020576257 649037107316853453566312041152512 1 0 rule108_17=true := by decide +kernel

theorem bound108 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 324518553658426726783156020576257 649037107316853453566312041152512 1 S) : 2^108*r^b≤200000000 := by
  have cases := restrict108 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule108_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule108_17_ok).elim

private theorem restrict109 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 649037107316853453566312041152513 1298074214633706907132624082305024 1 S) : r∈([3,5,104124649] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,104124649] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=216345702438951151188770680384171) (V:=324518553658426726783156020576256) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 104124649 := HighOddComponentPrimes.prime104124649
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=108172852258353999275559771756175) (V:=162259276829213363391578010288128) (g:=208249298) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=64903711355012399565335863053705) (V:=81129638414606681695789005144064) (g:=10) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule109_3 : Tree := (.force 104124649 (.force 5 (.clash 5)))
private theorem rule109_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 649037107316853453566312041152513 1298074214633706907132624082305024 1 0 rule109_3=true := by decide +kernel

private def rule109_5 : Tree := (.force 3 (.force 104124649 (.force 7 (.force 97 (.clash 7)))))
private theorem rule109_5_ok : checkWith HighOddComponentPrimes.test 5 5 25 649037107316853453566312041152513 1298074214633706907132624082305024 1 0 rule109_5=true := by decide +kernel

private def rule109_104124649 : Tree := (.force 3 (.force 2077756847362348863128179 (.force 5 (.clash 3))))
private theorem rule109_104124649_ok : checkWith HighOddComponentPrimes.test 4 104124649 10841942529373201 649037107316853453566312041152513 1298074214633706907132624082305024 1 0 rule109_104124649=true := by decide +kernel

theorem bound109 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 649037107316853453566312041152513 1298074214633706907132624082305024 1 S) : 2^109*r^b≤200000000 := by
  have cases := restrict109 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule109_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule109_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 104124649) big) rule109_104124649_ok).elim

private theorem restrict110 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1298074214633706907132624082305025 2596148429267413814265248164610048 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=778844528780224144279574449383015) (V:=1298074214633706907132624082305024) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=259614842926741381426524816461005) (V:=324518553658426726783156020576256) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule110_3 : Tree := (.force 5 (.clash 5))
private theorem rule110_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 1298074214633706907132624082305025 2596148429267413814265248164610048 1 0 rule110_3=true := by decide +kernel

private def rule110_5 : Tree := (.force 41 (.force 3 (.force 7 (.force 397 (.force 199 (.force 2113 (.clash 7)))))))
private theorem rule110_5_ok : checkWith HighOddComponentPrimes.test 7 5 25 1298074214633706907132624082305025 2596148429267413814265248164610048 1 0 rule110_5=true := by decide +kernel

theorem bound110 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1298074214633706907132624082305025 2596148429267413814265248164610048 1 S) : 2^110*r^b≤200000000 := by
  have cases := restrict110 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule110_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule110_5_ok).elim

end OddComponent101To110

#print axioms OddComponent101To110.bound101
#print axioms OddComponent101To110.bound102
#print axioms OddComponent101To110.bound103
#print axioms OddComponent101To110.bound104
#print axioms OddComponent101To110.bound105
#print axioms OddComponent101To110.bound106
#print axioms OddComponent101To110.bound107
#print axioms OddComponent101To110.bound108
#print axioms OddComponent101To110.bound109
#print axioms OddComponent101To110.bound110
