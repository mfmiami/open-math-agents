import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 11 to 16. -/
namespace OddComponent11To16
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict11 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2049 4096 1 S) : r∈([3,683] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,683] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=683) (V:=1024) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 683 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=171) (V:=256) (g:=2732) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule11_3 : Tree := (.force 683 (.force 19 (.force 5 (.branch 6 17 [(7,(.branch 3 14 [(11,(.branch 1 8 [])),(13,(.branch 2 14 []))])),(11,(.branch 4 15 [(13,(.clash 7))])),(13,(.clash 7))]))))
private theorem rule11_3_ok : check 6 3 9 2049 4096 1 0 rule11_3=true := by decide +kernel

private def branch0 : Tree := .branch 9 22 [
  (5,(.clash 3)),(7,(.branch 6 22 [(11,(.clash 3)),(13,(.branch 5 25 [(17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3))])),(17,(.clash 3)),(19,(.clash 5))])),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5))]

private def rule11_683 : Tree := (.force 3 branch0)
private theorem rule11_683_ok : check 5 683 466489 2049 4096 1 0 rule11_683=true := by decide +kernel

theorem bound11 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2049 4096 1 S) : 2^11*r^b≤200000000 := by
  have cases := restrict11 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule11_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 683) big) rule11_683_ok).elim

private theorem restrict12 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4097 8192 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2169) (V:=4096) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=723) (V:=1024) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule12_3 : Tree := (.force 17 (.force 241 (.force 11 (.clash 11))))
private theorem rule12_3_ok : check 4 3 9 4097 8192 1 0 rule12_3=true := by decide +kernel

private def rule12_17 : Tree := (.force 241 (.force 11 (.force 3 (.clash 11))))
private theorem rule12_17_ok : check 4 17 289 4097 8192 1 0 rule12_17=true := by decide +kernel

theorem bound12 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4097 8192 1 S) : 2^12*r^b≤200000000 := by
  have cases := restrict12 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule12_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule12_17_ok).elim

private theorem restrict13 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 8193 16384 1 S) : r∈([3,683,2731] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,683,2731] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2731) (V:=4096) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 2731 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=683) (V:=1024) (g:=10924) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 683 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=171) (V:=256) (g:=2732) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule13_3 : Tree := (.force 2731 (.force 683 (.force 19 (.force 5 (.branch 6 17 [(7,(.branch 3 14 [(11,(.branch 1 8 [])),(13,(.branch 2 14 []))])),(11,(.branch 4 15 [(13,(.clash 7))])),(13,(.clash 7))])))))
private theorem rule13_3_ok : check 7 3 9 8193 16384 1 0 rule13_3=true := by decide +kernel

private def branch1 : Tree := .branch 9 22 [
  (5,(.clash 3)),(7,(.branch 6 22 [(11,(.clash 3)),(13,(.branch 5 25 [(17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3))])),(17,(.clash 3)),(19,(.clash 5))])),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5))]

private def rule13_683 : Tree := (.force 3 (.force 2731 branch1))
private theorem rule13_683_ok : check 6 683 466489 8193 16384 1 0 rule13_683=true := by decide +kernel

private def branch2 : Tree := .branch 7 35 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 2 12 []))]

private def branch3 : Tree := .branch 8 29 [
  (11,(.clash 3)),(13,branch2),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3))]

private def branch4 : Tree := .branch 11 27 [
  (5,(.clash 3)),(7,branch3),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3))]

private def rule13_2731 : Tree := (.force 3 branch4)
private theorem rule13_2731_ok : check 5 2731 7458361 8193 16384 1 0 rule13_2731=true := by decide +kernel

theorem bound13 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 8193 16384 1 S) : 2^13*r^b≤200000000 := by
  have cases := restrict13 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule13_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 683) big) rule13_683_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2731) big) rule13_2731_ok).elim

private theorem restrict14 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 16385 32768 1 S) : r∈([3,5,29] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,29] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=9831) (V:=16384) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3277) (V:=4096) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 29 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1695) (V:=2048) (g:=58) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule14_3 : Tree := (.force 5 (.force 29 (.clash 5)))
private theorem rule14_3_ok : check 3 3 9 16385 32768 1 0 rule14_3=true := by decide +kernel

private def rule14_5 : Tree := (.force 29 (.force 3 (.force 113 (.clash 3))))
private theorem rule14_5_ok : check 4 5 25 16385 32768 1 0 rule14_5=true := by decide +kernel

private def rule14_29 : Tree := (.force 5 (.force 3 (.force 113 (.clash 3))))
private theorem rule14_29_ok : check 4 29 841 16385 32768 1 0 rule14_29=true := by decide +kernel

theorem bound14 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 16385 32768 1 S) : 2^14*r^b≤200000000 := by
  have cases := restrict14 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule14_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule14_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 29) big) rule14_29_ok).elim

private theorem restrict15 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 32769 65536 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=10923) (V:=16384) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule15_3 : Tree := (.force 11 (.force 331 (.force 83 (.force 7 (.branch 6 17 [(5,(.branch 5 29 [(13,(.clash 7)),(17,(.branch 4 35 [(19,(.branch 2 33 [(23,.parity),(29,(.clash 5)),(31,.parity)])),(23,(.branch 1 14 [])),(29,(.branch 3 38 [(31,.parity),(37,(.clash 19))])),(31,.parity)])),(19,(.branch 3 25 [(23,(.branch 0 3 []))])),(23,(.branch 2 16 []))])),(13,(.clash 7))])))))
private theorem rule15_3_ok : check 9 3 9 32769 65536 1 0 rule15_3=true := by decide +kernel

theorem bound15 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 32769 65536 1 S) : 2^15*r^b≤200000000 := by
  have cases := restrict15 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule15_3_ok).elim

private theorem restrict16 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 65537 131072 1 S) : r∈([3,65537] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,65537] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 65537 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=32769) (V:=65536) (g:=131074) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=10923) (V:=16384) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule16_3 : Tree := (.force 65537 (.force 11 (.force 331 (.force 83 (.force 7 (.branch 6 17 [(5,(.branch 5 29 [(13,(.clash 7)),(17,(.branch 4 35 [(19,(.branch 2 33 [(23,.parity),(29,(.clash 5)),(31,.parity)])),(23,(.branch 1 14 [])),(29,(.branch 3 38 [(31,.parity),(37,(.clash 19))])),(31,.parity)])),(19,(.branch 3 25 [(23,(.branch 0 3 []))])),(23,(.branch 2 16 []))])),(13,(.clash 7))]))))))
private theorem rule16_3_ok : check 10 3 9 65537 131072 1 0 rule16_3=true := by decide +kernel

private def branch5 : Tree := .branch 2 1508 [
  (641,.high),(643,.high),(647,.high),(653,.high),
  (659,.high),(661,.high),(673,.high),(677,.high),
  (683,.high),(691,.high),(701,.high),(709,.high),
  (719,.high),(727,.high),(733,.high),(739,.high),
  (743,.high),(751,.high),(757,(.clash 379)),(761,(.clash 3)),
  (769,(.clash 5)),(773,(.clash 3)),(787,(.clash 197)),(797,(.clash 3)),
  (809,(.clash 3)),(811,(.clash 7)),(821,(.clash 3)),(823,.parity),
  (827,(.clash 3)),(829,(.clash 5)),(839,.parity),(853,(.clash 7)),
  (857,(.clash 3)),(859,(.clash 5)),(863,.parity),(877,(.clash 439)),
  (881,(.clash 3)),(883,(.clash 17)),(887,.parity),(907,(.clash 227)),
  (911,.parity),(919,.parity),(929,(.clash 3)),(937,(.clash 7)),
  (941,(.clash 3)),(947,(.clash 3)),(953,(.clash 3)),(967,.parity),
  (971,(.clash 3)),(977,(.clash 3)),(983,.parity),(991,.parity),
  (997,(.clash 499)),(1009,(.clash 5)),(1013,(.clash 3)),(1019,(.clash 3)),
  (1021,(.clash 7)),(1031,.parity),(1033,(.clash 11)),(1039,.parity),
  (1049,(.clash 3)),(1051,(.clash 263)),(1061,(.clash 3)),(1063,.parity),
  (1069,(.clash 5)),(1087,.parity),(1091,(.clash 3)),(1093,(.clash 547)),
  (1097,(.clash 3)),(1103,.parity),(1109,(.clash 3)),(1117,(.clash 43)),
  (1123,(.clash 281)),(1129,(.clash 5)),(1151,.parity),(1153,(.clash 577)),
  (1163,(.clash 3)),(1171,(.clash 293)),(1181,(.clash 3)),(1187,(.clash 3)),
  (1193,(.clash 3)),(1201,(.clash 601)),(1213,(.clash 607)),(1217,(.clash 3)),
  (1223,.parity),(1229,(.clash 3)),(1231,.parity),(1237,(.clash 619)),
  (1249,(.clash 5)),(1259,(.clash 3)),(1277,(.clash 3)),(1279,.parity),
  (1283,(.clash 3)),(1289,(.clash 3)),(1291,(.clash 17)),(1297,(.clash 11)),
  (1301,(.clash 3)),(1303,.parity),(1307,(.clash 3)),(1319,.parity),
  (1321,(.clash 661)),(1327,.parity),(1361,(.clash 3)),(1367,.parity),
  (1373,(.clash 3)),(1381,(.clash 691)),(1399,.parity),(1409,(.clash 3)),
  (1423,.parity),(1427,(.clash 3)),(1429,(.clash 5)),(1433,(.clash 3)),
  (1439,.parity),(1447,.parity),(1451,(.clash 3)),(1453,(.clash 727)),
  (1459,(.clash 5)),(1471,.parity),(1481,(.clash 3)),(1483,(.clash 7)),
  (1487,.parity),(1489,(.clash 5)),(1493,(.clash 3)),(1499,(.clash 3))]

private def branch6 : Tree := .branch 5 1718 [
  (83,.high),(89,.high),(97,.high),(101,.high),
  (103,.high),(107,.high),(109,.high),(113,.high),
  (127,.high),(131,.high),(137,.high),(139,.high),
  (149,.high),(151,.high),(157,.high),(163,.high),
  (167,.high),(173,.high),(179,.high),(181,.high),
  (191,.high),(193,.high),(197,.high),(199,.high),
  (211,.high),(223,.high),(227,.high),(229,.high),
  (233,.high),(239,.high),(241,.high),(251,.high),
  (257,.high),(263,.high),(269,.high),(271,.high),
  (277,.high),(281,.high),(283,.high),(293,.high),
  (307,.high),(311,.high),(313,.high),(317,.high),
  (331,.high),(337,.high),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 5)),(383,.parity),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3)),(409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),
  (449,(.clash 3)),(457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),
  (467,(.clash 3)),(479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),
  (499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),
  (523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),
  (563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),
  (587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),
  (607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),
  (631,branch5),(641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),
  (653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),
  (677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),
  (709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),
  (739,(.clash 5)),(743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379)),
  (761,(.clash 3)),(769,(.clash 5)),(773,(.clash 3)),(787,(.clash 197)),
  (797,(.clash 3)),(809,(.clash 3)),(811,(.clash 7)),(821,(.clash 3)),
  (823,(.clash 103)),(827,(.clash 3)),(829,(.clash 5)),(839,(.clash 3)),
  (853,(.clash 7)),(857,(.clash 3)),(859,(.clash 5)),(863,(.clash 3)),
  (877,(.clash 439)),(881,(.clash 3)),(883,(.clash 17)),(887,(.clash 3)),
  (907,(.clash 227)),(911,(.clash 3)),(919,(.clash 5)),(929,(.clash 3)),
  (937,(.clash 7)),(941,(.clash 3)),(947,(.clash 3)),(953,(.clash 3)),
  (967,(.clash 11)),(971,(.clash 3)),(977,(.clash 3)),(983,(.clash 3)),
  (991,(.clash 31)),(997,(.clash 499)),(1009,(.clash 5)),(1013,(.clash 3)),
  (1019,(.clash 3)),(1021,(.clash 7)),(1031,(.clash 3)),(1033,(.clash 11)),
  (1039,(.clash 5)),(1049,(.clash 3)),(1051,(.clash 263)),(1061,(.clash 3)),
  (1063,(.clash 7)),(1069,(.clash 5)),(1087,.parity),(1091,(.clash 3)),
  (1093,(.clash 547)),(1097,(.clash 3)),(1103,(.clash 3)),(1109,(.clash 3)),
  (1117,(.clash 43)),(1123,(.clash 281)),(1129,(.clash 5)),(1151,.parity),
  (1153,(.clash 577)),(1163,(.clash 3)),(1171,(.clash 293)),(1181,(.clash 3)),
  (1187,(.clash 3)),(1193,(.clash 3)),(1201,(.clash 601)),(1213,(.clash 607)),
  (1217,(.clash 3)),(1223,(.clash 3)),(1229,(.clash 3)),(1231,(.clash 7)),
  (1237,(.clash 619)),(1249,(.clash 5)),(1259,(.clash 3)),(1277,(.clash 3)),
  (1279,.parity),(1283,(.clash 3)),(1289,(.clash 3)),(1291,(.clash 17)),
  (1297,(.clash 11)),(1301,(.clash 3)),(1303,(.clash 163)),(1307,(.clash 3)),
  (1319,(.clash 3)),(1321,(.clash 661)),(1327,(.clash 83)),(1361,(.clash 3)),
  (1367,(.clash 3)),(1373,(.clash 3)),(1381,(.clash 691)),(1399,(.clash 5)),
  (1409,(.clash 3)),(1423,(.clash 89)),(1427,(.clash 3)),(1429,(.clash 5)),
  (1433,(.clash 3)),(1439,(.clash 3)),(1447,(.clash 181)),(1451,(.clash 3)),
  (1453,(.clash 727)),(1459,(.clash 5)),(1471,.parity),(1481,(.clash 3)),
  (1483,(.clash 7)),(1487,(.clash 3)),(1489,(.clash 5)),(1493,(.clash 3)),
  (1499,(.clash 3)),(1511,(.clash 3)),(1523,(.clash 3)),(1531,(.clash 383)),
  (1543,(.clash 193)),(1549,(.clash 5)),(1553,(.clash 3)),(1559,(.clash 3)),
  (1567,(.clash 7)),(1571,(.clash 3)),(1579,(.clash 5)),(1583,(.clash 3)),
  (1597,(.clash 17)),(1601,(.clash 3)),(1607,(.clash 3)),(1609,(.clash 5)),
  (1613,(.clash 3)),(1619,(.clash 3)),(1621,(.clash 811)),(1627,(.clash 11)),
  (1637,(.clash 3)),(1657,(.clash 829)),(1663,.parity),(1667,(.clash 3)),
  (1669,(.clash 5)),(1693,(.clash 7)),(1697,(.clash 3)),(1699,(.clash 5)),
  (1709,(.clash 3))]

private def branch7 : Tree := .branch 6 1030 [
  (107,.high),(109,.high),(113,.high),(127,.high),
  (131,.high),(137,.high),(139,.high),(149,.high),
  (151,.high),(157,.high),(163,.high),(167,.high),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 23)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 19)),
  (383,.parity),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 41)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 7)),(439,(.clash 11)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 31)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 71)),
  (719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),(739,(.clash 37)),
  (743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379)),(761,(.clash 3)),
  (769,(.clash 7)),(773,(.clash 3)),(787,(.clash 197)),(797,(.clash 3)),
  (809,(.clash 3)),(811,(.clash 7)),(821,(.clash 3)),(823,(.branch 3 650 [])),
  (827,(.clash 3)),(829,(.clash 83)),(839,(.clash 3)),(853,(.clash 7)),
  (857,(.clash 3)),(859,(.clash 43)),(863,(.clash 3)),(877,(.clash 439)),
  (881,(.clash 3)),(883,(.clash 13)),(887,(.clash 3)),(907,(.clash 227)),
  (911,(.clash 3)),(919,(.clash 23)),(929,(.clash 3)),(937,(.clash 7)),
  (941,(.clash 3)),(947,(.clash 3)),(953,(.clash 3)),(967,(.clash 11)),
  (971,(.clash 3)),(977,(.clash 3)),(983,(.clash 3)),(991,(.clash 31)),
  (997,(.clash 499)),(1009,(.clash 101)),(1013,(.clash 3)),(1019,(.clash 3)),
  (1021,(.clash 7))]

private def branch8 : Tree := .branch 2 262 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 7)),(149,(.clash 3)),
  (151,.parity),(157,(.clash 79)),(163,(.clash 41)),(167,.parity),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,.parity),
  (193,(.clash 97)),(197,(.clash 3)),(199,.parity),(211,(.clash 53)),
  (223,.parity),(227,(.clash 3)),(229,(.clash 23)),(233,(.clash 3)),
  (239,.parity),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3))]

private def branch9 : Tree := .branch 9 581 [
  (17,.high),(19,.high),(23,.high),(29,.high),
  (31,.high),(37,.high),(41,.high),(43,.high),
  (47,.high),(53,.high),(59,.high),(61,.high),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,branch6),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,branch7),(107,(.clash 3)),(109,(.clash 11)),(113,(.clash 3)),
  (127,branch8),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 7)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 23)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 19)),(383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3)),(409,(.clash 41)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 7)),(439,(.clash 11)),(443,(.clash 3)),
  (449,(.clash 3)),(457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),
  (467,(.clash 3)),(479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),
  (499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),
  (523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),
  (563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17))]

private def branch10 : Tree := .branch 2 471 [
  (439,.parity),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,.parity),(467,(.clash 3))]

private def branch11 : Tree := .branch 3 458 [
  (37,.high),(41,.high),(43,.high),(47,.high),
  (53,.high),(59,.high),(61,.high),(67,.high),
  (71,.high),(73,.high),(79,.high),(83,.high),
  (89,.high),(97,.high),(101,.high),(103,.high),
  (107,.high),(109,.high),(113,.high),(127,.high),
  (131,.high),(137,.high),(139,.high),(149,.high),
  (151,.high),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,.parity),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,.parity),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,.parity),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,.parity),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,.parity),(373,(.clash 11)),(379,(.clash 5)),
  (383,.parity),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,.parity),
  (433,branch10),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229))]

private def branch12 : Tree := .branch 2 279 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,.parity),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,.parity),
  (269,(.clash 3)),(271,.parity),(277,(.clash 139))]

private def branch13 : Tree := .branch 7 602 [
  (41,.high),(43,.high),(47,.high),(53,.high),
  (59,.high),(61,.high),(67,.high),(71,.high),
  (73,.high),(79,.high),(83,.high),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,(.branch 0 3 [])),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.clash 19)),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),(223,branch12),
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 31)),
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),(479,(.clash 3)),
  (487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),
  (509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),
  (547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),
  (571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),
  (599,(.clash 3)),(601,(.clash 43))]

private def branch14 : Tree := .branch 8 209 [
  (23,.high),(29,(.clash 3)),(31,branch11),(37,branch13),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,(.branch 1 33 [])),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.branch 5 158 [(157,(.clash 79))])),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5))]

private def branch15 : Tree := .branch 4 96 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.branch 0 3 [])),
  (83,(.clash 3)),(89,(.clash 3))]

private def branch16 : Tree := .branch 5 86 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch15),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.branch 1 22 [])),(83,(.clash 3))]

private def branch17 : Tree := .branch 10 112 [
  (11,(.clash 3)),(13,branch9),(17,(.clash 3)),(19,branch14),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch16),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.branch 6 78 [])),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 11))]

private def branch18 : Tree := .branch 10 69 [
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17))]

private def branch19 : Tree := .branch 11 64 [
  (23,(.clash 3)),(29,(.clash 3)),(31,(.branch 6 43 [(37,(.branch 5 44 [(41,(.clash 3)),(43,(.clash 11))])),(41,(.clash 3))])),(37,branch18),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31))]

private def branch20 : Tree := .branch 13 58 [
  (7,branch17),(11,(.clash 3)),(13,(.clash 7)),(17,(.clash 3)),
  (19,branch19),(23,(.clash 3)),(29,(.clash 3)),(31,(.branch 8 42 [(37,(.clash 19)),(41,(.clash 3))])),
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3))]

private def branch21 : Tree := .branch 6 68 [
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17))]

private def branch22 : Tree := .branch 8 72 [
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,(.branch 3 38 [(37,(.clash 19))])),(37,(.clash 19)),(41,(.clash 3)),(43,branch21),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3))]

private def branch23 : Tree := .branch 9 49 [
  (13,branch22),(17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),
  (29,(.clash 3)),(31,(.branch 4 26 [])),(37,(.clash 19)),(41,(.clash 3)),
  (43,(.branch 7 43 [])),(47,(.clash 3))]

private def branch24 : Tree := .branch 7 45 [
  (29,(.clash 3)),(31,(.branch 2 16 [])),(37,(.clash 19)),(41,(.clash 3)),
  (43,(.clash 11))]

private def branch25 : Tree := .branch 10 51 [
  (17,(.clash 3)),(19,(.clash 5)),(23,branch24),(29,(.clash 5)),
  (31,(.branch 5 30 [])),(37,(.clash 19)),(41,(.clash 7)),(43,(.clash 11)),
  (47,(.branch 6 34 []))]

private def branch26 : Tree := .branch 11 40 [
  (11,branch23),(13,branch25),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.branch 8 35 [(29,(.clash 3)),(31,(.branch 3 15 []))])),(29,(.clash 5)),(31,(.branch 6 25 [])),(37,(.clash 19))]

private def branch27 : Tree := .branch 12 38 [
  (13,(.clash 7)),(17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),
  (29,(.clash 3)),(31,(.branch 7 24 [])),(37,(.clash 19))]

private def branch28 : Tree := .branch 14 35 [
  (5,branch20),(7,branch26),(11,branch27),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.branch 11 30 [(29,(.clash 3))])),(29,(.clash 5)),
  (31,(.branch 9 24 []))]

private def branch29 : Tree := .branch 16 23 [
  (3,branch28),(5,(.clash 3)),(7,(.branch 13 23 [(11,(.clash 3)),(13,(.branch 12 25 [(17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3))])),(17,(.clash 3)),(19,(.clash 5))])),(11,(.clash 3)),
  (13,(.clash 7)),(17,(.clash 3)),(19,(.clash 5))]

private def rule16_65537 : Tree := branch29
private theorem rule16_65537_ok : check 8 65537 4295098369 65537 131072 1 0 rule16_65537=true := by decide +kernel

theorem bound16 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 65537 131072 1 S) : 2^16*r^b≤200000000 := by
  have cases := restrict16 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule16_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 65537) big) rule16_65537_ok).elim

end OddComponent11To16

#print axioms OddComponent11To16.bound11
#print axioms OddComponent11To16.bound12
#print axioms OddComponent11To16.bound13
#print axioms OddComponent11To16.bound14
#print axioms OddComponent11To16.bound15
#print axioms OddComponent11To16.bound16
