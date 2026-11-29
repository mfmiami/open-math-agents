import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 1 to 10. -/
namespace OddComponent01To10
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict1 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 3 4 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=1) (V:=1) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  exact st0.high (by decide) (by decide +kernel)

private def rule1_3 : Tree := (.branch 1 4 [])
private theorem rule1_3_ok : check 1 3 27 3 4 1 0 rule1_3=true := by decide +kernel

theorem bound1 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 3 4 1 S) : 2^1*r^b≤200000000 := by
  have cases := restrict1 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · by_cases enough : 3≤b
    · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) enough) rule1_3_ok).elim
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b≤2))).trans (by decide +kernel)

private theorem restrict2 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 5 8 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3) (V:=4) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1) (V:=1) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  exact st1.high (by decide) (by decide +kernel)

private def rule2_3 : Tree := (.force 5 (.branch 1 6 []))
private theorem rule2_3_ok : check 2 3 9 5 8 1 0 rule2_3=true := by decide +kernel

private def rule2_5 : Tree := (.branch 2 5 [(3,(.branch 0 3 []))])
private theorem rule2_5_ok : check 2 5 25 5 8 1 0 rule2_5=true := by decide +kernel

theorem bound2 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 5 8 1 S) : 2^2*r^b≤200000000 := by
  have cases := restrict2 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule2_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule2_5_ok).elim

private theorem restrict3 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9 16 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3) (V:=4) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule3_3 : Tree := (.branch 3 6 [(5,(.branch 2 7 []))])
private theorem rule3_3_ok : check 2 3 9 9 16 1 0 rule3_3=true := by decide +kernel

theorem bound3 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9 16 1 S) : 2^3*r^b≤200000000 := by
  have cases := restrict3 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule3_3_ok).elim

private theorem restrict4 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 17 32 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=9) (V:=16) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3) (V:=4) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule4_3 : Tree := (.force 17 (.branch 3 6 [(5,(.branch 2 7 []))]))
private theorem rule4_3_ok : check 3 3 9 17 32 1 0 rule4_3=true := by decide +kernel

private def rule4_17 : Tree := (.branch 4 6 [(3,(.branch 2 6 [(5,(.branch 1 6 []))])),(5,(.clash 3))])
private theorem rule4_17_ok : check 3 17 289 17 32 1 0 rule4_17=true := by decide +kernel

theorem bound4 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 17 32 1 S) : 2^4*r^b≤200000000 := by
  have cases := restrict4 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule4_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule4_17_ok).elim

private theorem restrict5 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 33 64 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11) (V:=16) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3) (V:=4) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule5_3 : Tree := (.force 11 (.branch 3 6 [(5,(.branch 2 7 []))]))
private theorem rule5_3_ok : check 3 3 9 33 64 1 0 rule5_3=true := by decide +kernel

private def rule5_11 : Tree := (.force 3 (.branch 3 8 [(5,(.clash 3)),(7,(.branch 0 3 []))]))
private theorem rule5_11_ok : check 3 11 121 33 64 1 0 rule5_11=true := by decide +kernel

theorem bound5 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 33 64 1 S) : 2^5*r^b≤200000000 := by
  have cases := restrict5 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule5_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule5_11_ok).elim

private theorem restrict6 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 65 128 1 S) : r∈([3,5,7,13] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=39) (V:=64) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13) (V:=16) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=7) (V:=8) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1) (V:=1) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  exact st3.high (by decide) (by decide +kernel)

private def rule6_3 : Tree := (.force 5 (.force 13 (.force 7 (.branch 1 6 []))))
private theorem rule6_3_ok : check 4 3 9 65 128 1 0 rule6_3=true := by decide +kernel

private def rule6_5 : Tree := (.force 13 (.force 7 (.branch 2 5 [(3,(.branch 0 3 []))])))
private theorem rule6_5_ok : check 4 5 25 65 128 1 0 rule6_5=true := by decide +kernel

private def rule6_7 : Tree := (.force 5 (.force 3 (.force 13 (.branch 2 18 [(11,(.clash 3)),(17,(.clash 3))]))))
private theorem rule6_7_ok : check 5 7 49 65 128 1 0 rule6_7=true := by decide +kernel

private def rule6_13 : Tree := (.force 5 (.force 3 (.branch 3 15 [(7,(.branch 0 3 [])),(11,(.clash 3))])))
private theorem rule6_13_ok : check 4 13 169 65 128 1 0 rule6_13=true := by decide +kernel

theorem bound6 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 65 128 1 S) : 2^6*r^b≤200000000 := by
  have cases := restrict6 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule6_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule6_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule6_7_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule6_13_ok).elim

private theorem restrict7 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 129 256 1 S) : r∈([3,11,43] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=43) (V:=64) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=11) (V:=16) (g:=172) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3) (V:=4) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule7_3 : Tree := (.force 43 (.force 11 (.branch 3 6 [(5,(.branch 2 7 []))])))
private theorem rule7_3_ok : check 4 3 9 129 256 1 0 rule7_3=true := by decide +kernel

private def rule7_11 : Tree := (.force 3 (.force 43 (.branch 3 8 [(5,(.clash 3)),(7,(.branch 0 3 []))])))
private theorem rule7_11_ok : check 4 11 121 129 256 1 0 rule7_11=true := by decide +kernel

private def rule7_43 : Tree := (.force 3 (.branch 5 13 [(5,(.clash 3)),(7,(.branch 2 8 [])),(11,(.clash 3))]))
private theorem rule7_43_ok : check 3 43 1849 129 256 1 0 rule7_43=true := by decide +kernel

theorem bound7 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 129 256 1 S) : 2^7*r^b≤200000000 := by
  have cases := restrict7 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule7_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule7_11_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule7_43_ok).elim

private theorem restrict8 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 257 512 1 S) : r∈([3,11,43,257] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,257] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 257 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=129) (V:=256) (g:=514) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=43) (V:=64) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=11) (V:=16) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=3) (V:=4) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule8_3 : Tree := (.force 257 (.force 43 (.force 11 (.branch 3 6 [(5,(.branch 2 7 []))]))))
private theorem rule8_3_ok : check 5 3 9 257 512 1 0 rule8_3=true := by decide +kernel

private def rule8_11 : Tree := (.force 257 (.force 3 (.force 43 (.branch 3 8 [(5,(.clash 3)),(7,(.branch 0 3 []))]))))
private theorem rule8_11_ok : check 5 11 121 257 512 1 0 rule8_11=true := by decide +kernel

private def rule8_43 : Tree := (.force 257 (.force 3 (.branch 5 13 [(5,(.clash 3)),(7,(.branch 2 8 [])),(11,(.clash 3))])))
private theorem rule8_43_ok : check 4 43 1849 257 512 1 0 rule8_43=true := by decide +kernel

private def branch0 : Tree := .branch 1 86 [
  (17,.high),(19,.high),(23,.high),(29,.high),
  (31,.high),(37,.high),(41,.high),(43,.high),
  (47,.high),(53,.high),(59,.high),(61,.high),
  (67,.high),(71,.high),(73,.high),(79,.high),
  (83,.high)]

private def branch1 : Tree := .branch 5 23 [
  (7,(.branch 2 23 [(11,.high),(13,branch0),(17,(.clash 3)),(19,(.branch 0 3 []))])),(11,(.clash 3)),(13,(.clash 7)),(17,(.clash 3)),
  (19,(.branch 3 18 []))]

private def rule8_257 : Tree := (.branch 8 12 [(3,(.branch 6 15 [(5,branch1),(7,(.branch 3 11 [])),(11,(.branch 4 13 [])),(13,(.clash 7))])),(5,(.clash 3)),(7,(.branch 5 9 [])),(11,(.clash 3))])
private theorem rule8_257_ok : check 6 257 66049 257 512 1 0 rule8_257=true := by decide +kernel

theorem bound8 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 257 512 1 S) : 2^8*r^b≤200000000 := by
  have cases := restrict8 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule8_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule8_11_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule8_43_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 257) big) rule8_257_ok).elim

private theorem restrict9 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 513 1024 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=171) (V:=256) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule9_3 : Tree := (.force 19 (.force 5 (.branch 6 17 [(7,(.branch 3 14 [(11,(.branch 1 8 [])),(13,(.branch 2 14 []))])),(11,(.branch 4 15 [(13,(.clash 7))])),(13,(.clash 7))])))
private theorem rule9_3_ok : check 5 3 9 513 1024 1 0 rule9_3=true := by decide +kernel

theorem bound9 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 513 1024 1 S) : 2^9*r^b≤200000000 := by
  have cases := restrict9 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule9_3_ok).elim

private theorem restrict10 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1025 2048 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=615) (V:=1024) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=205) (V:=256) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule10_3 : Tree := (.force 5 (.clash 5))
private theorem rule10_3_ok : check 2 3 9 1025 2048 1 0 rule10_3=true := by decide +kernel

private def rule10_5 : Tree := (.force 41 (.force 3 (.force 7 (.branch 4 19 [(11,(.clash 3)),(13,(.clash 7)),(17,(.clash 3))]))))
private theorem rule10_5_ok : check 5 5 25 1025 2048 1 0 rule10_5=true := by decide +kernel

theorem bound10 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1025 2048 1 S) : 2^10*r^b≤200000000 := by
  have cases := restrict10 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule10_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule10_5_ok).elim

end OddComponent01To10

#print axioms OddComponent01To10.bound1
#print axioms OddComponent01To10.bound2
#print axioms OddComponent01To10.bound3
#print axioms OddComponent01To10.bound4
#print axioms OddComponent01To10.bound5
#print axioms OddComponent01To10.bound6
#print axioms OddComponent01To10.bound7
#print axioms OddComponent01To10.bound8
#print axioms OddComponent01To10.bound9
#print axioms OddComponent01To10.bound10
