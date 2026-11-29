import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 51 to 60. -/
namespace OddComponent51To60
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict51 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2251799813685249 4503599627370496 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=750599937895083) (V:=1125899906842624) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule51_3 : Tree := (.force 307 (.force 7 (.force 11 (.force 2857 (.force 1429 (.force 5 (.clash 11)))))))
private theorem rule51_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 2251799813685249 4503599627370496 1 0 rule51_3=true := by decide +kernel

theorem bound51 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2251799813685249 4503599627370496 1 S) : 2^51*r^b≤200000000 := by
  have cases := restrict51 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule51_3_ok).elim

private theorem restrict52 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4503599627370497 9007199254740992 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2384258626254969) (V:=4503599627370496) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=794752875418323) (V:=1125899906842624) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule52_3 : Tree := (.force 17 (.force 858001 (.force 19 (.force 5 (.force 67 (.clash 17))))))
private theorem rule52_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 4503599627370497 9007199254740992 1 0 rule52_3=true := by decide +kernel

private def rule52_17 : Tree := (.force 858001 (.force 19 (.force 5 (.force 3 (.force 67 (.force 337 (.force 13 (.force 7 .high))))))))
private theorem rule52_17_ok : checkWith HighOddComponentPrimes.test 9 17 289 4503599627370497 9007199254740992 1 0 rule52_17=true := by decide +kernel

theorem bound52 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4503599627370497 9007199254740992 1 S) : 2^52*r^b≤200000000 := by
  have cases := restrict52 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule52_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule52_17_ok).elim

private theorem restrict53 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9007199254740993 18014398509481984 1 S) : r∈([3,107] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,107] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3002399751580331) (V:=4503599627370496) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 107 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=757614890585691) (V:=1125899906842624) (g:=428) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule53_3 : Tree := (.force 107 (.force 28059810762433 (.force 11 (.force 1275445943747 (.force 29 (.force 5 (.force 1221691517 (.force 22623917 (.force 139 (.clash 5))))))))))
private theorem rule53_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 9007199254740993 18014398509481984 1 0 rule53_3=true := by decide +kernel

private def rule53_107 : Tree := (.force 3 (.force 28059810762433 (.force 11 (.clash 3))))
private theorem rule53_107_ok : checkWith HighOddComponentPrimes.test 4 107 11449 9007199254740993 18014398509481984 1 0 rule53_107=true := by decide +kernel

theorem bound53 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9007199254740993 18014398509481984 1 S) : 2^53*r^b≤200000000 := by
  have cases := restrict53 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule53_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 107) big) rule53_107_ok).elim

private theorem restrict54 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 18014398509481985 36028797018963968 1 S) : r∈([3,5,7,13,37] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,37] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=10808639105689191) (V:=18014398509481984) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3602879701896397) (V:=4503599627370496) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1940012147174983) (V:=2251799813685248) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=277144592453569) (V:=281474976710656) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 37 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=142317493422103) (V:=140737488355328) (g:=74) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  exact st4.high (by decide) (by decide +kernel)

private def rule54_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 37 (.force 19 (.clash 5))))))
private theorem rule54_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 18014398509481985 36028797018963968 1 0 rule54_3=true := by decide +kernel

private def rule54_5 : Tree := (.force 13 (.force 7 (.force 37 (.force 19 (.force 109 (.force 11 (.force 3 (.force 279073 (.force 246241 (.force 139537 (.clash 7)))))))))))
private theorem rule54_5_ok : checkWith HighOddComponentPrimes.test 11 5 25 18014398509481985 36028797018963968 1 0 rule54_5=true := by decide +kernel

private def rule54_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 37 (.force 19 (.clash 5))))))
private theorem rule54_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 18014398509481985 36028797018963968 1 0 rule54_7=true := by decide +kernel

private def rule54_13 : Tree := (.force 5 (.force 3 (.force 37 (.force 19 (.clash 5)))))
private theorem rule54_13_ok : checkWith HighOddComponentPrimes.test 5 13 169 18014398509481985 36028797018963968 1 0 rule54_13=true := by decide +kernel

private def rule54_37 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 109 (.clash 5))))))
private theorem rule54_37_ok : checkWith HighOddComponentPrimes.test 6 37 1369 18014398509481985 36028797018963968 1 0 rule54_37=true := by decide +kernel

theorem bound54 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 18014398509481985 36028797018963968 1 S) : 2^54*r^b≤200000000 := by
  have cases := restrict54 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule54_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule54_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule54_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule54_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 37) big) rule54_37_ok).elim

private theorem restrict55 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 36028797018963969 72057594037927936 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=12009599006321323) (V:=18014398509481984) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3275345183542179) (V:=4503599627370496) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule55_3 : Tree := (.force 11 (.clash 11))
private theorem rule55_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 36028797018963969 72057594037927936 1 0 rule55_3=true := by decide +kernel

private def rule55_11 : Tree := (.force 3 (.force 683 (.clash 3)))
private theorem rule55_11_ok : checkWith HighOddComponentPrimes.test 3 11 121 36028797018963969 72057594037927936 1 0 rule55_11=true := by decide +kernel

theorem bound55 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 36028797018963969 72057594037927936 1 S) : 2^55*r^b≤200000000 := by
  have cases := restrict55 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule55_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule55_11_ok).elim

private theorem restrict56 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 72057594037927937 144115188075855872 1 S) : r∈([3,11,43,257] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,257] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 257 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=36168986890633089) (V:=72057594037927936) (g:=514) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=12056328963544363) (V:=18014398509481984) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3084177176720651) (V:=4503599627370496) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=841139230014723) (V:=1125899906842624) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule56_3 : Tree := (.force 257 (.force 43 (.force 11 (.force 5153 (.force 859 (.force 5 (.clash 43)))))))
private theorem rule56_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 72057594037927937 144115188075855872 1 0 rule56_3=true := by decide +kernel

private def rule56_11 : Tree := (.force 257 (.force 3 (.force 43 (.force 5153 (.clash 3)))))
private theorem rule56_11_ok : checkWith HighOddComponentPrimes.test 5 11 121 72057594037927937 144115188075855872 1 0 rule56_11=true := by decide +kernel

private def rule56_43 : Tree := (.force 257 (.force 3 (.force 5153 (.clash 3))))
private theorem rule56_43_ok : checkWith HighOddComponentPrimes.test 4 43 1849 72057594037927937 144115188075855872 1 0 rule56_43=true := by decide +kernel

private def rule56_257 : Tree := (.force 5153 (.force 3 (.force 859 (.force 5 (.clash 3)))))
private theorem rule56_257_ok : checkWith HighOddComponentPrimes.test 5 257 66049 72057594037927937 144115188075855872 1 0 rule56_257=true := by decide +kernel

theorem bound56 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 72057594037927937 144115188075855872 1 S) : 2^56*r^b≤200000000 := by
  have cases := restrict56 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule56_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule56_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule56_43_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 257) big) rule56_257_ok).elim

private theorem restrict57 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 144115188075855873 288230376151711744 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=48038396025285291) (V:=72057594037927936) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule57_3 : Tree := (.force 571 (.force 11 (.force 13 (.force 7 (.force 174763 (.force 43691 (.clash 11)))))))
private theorem rule57_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 144115188075855873 288230376151711744 1 0 rule57_3=true := by decide +kernel

theorem bound57 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 144115188075855873 288230376151711744 1 S) : 2^57*r^b≤200000000 := by
  have cases := restrict57 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule57_3_ok).elim

private theorem restrict58 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 288230376151711745 576460752303423488 1 S) : r∈([3,5,536903681] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,536903681] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=172938225691027047) (V:=288230376151711744) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=57646075230342349) (V:=72057594037927936) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 536903681 := HighOddComponentPrimes.prime536903681
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=28823037668854989) (V:=36028797018963968) (g:=1073807362) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule58_3 : Tree := (.force 5 (.force 536903681 (.force 7 (.clash 7))))
private theorem rule58_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 288230376151711745 576460752303423488 1 0 rule58_3=true := by decide +kernel

private def rule58_5 : Tree := (.force 536903681 (.force 3 (.force 7 (.clash 7))))
private theorem rule58_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 288230376151711745 576460752303423488 1 0 rule58_5=true := by decide +kernel

private def rule58_536903681 : Tree := (.force 5 (.force 3 (.force 107367629 (.clash 3))))
private theorem rule58_536903681_ok : checkWith HighOddComponentPrimes.test 4 536903681 288265562671349761 288230376151711745 576460752303423488 1 0 rule58_536903681=true := by decide +kernel

theorem bound58 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 288230376151711745 576460752303423488 1 S) : 2^58*r^b≤200000000 := by
  have cases := restrict58 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule58_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule58_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 536903681) big) rule58_536903681_ok).elim

private theorem restrict59 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 576460752303423489 1152921504606846976 1 S) : r∈([3,5,7,13,109,2833] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,109,2833] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=192153584101141163) (V:=288230376151711744) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 2833 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=96110705496405587) (V:=144115188075855872) (g:=5666) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=51751918344218393) (V:=72057594037927936) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=7393131192031199) (V:=9007199254740992) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 109 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=3730479041850605) (V:=4503599627370496) (g:=218) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  have st5 := st4.take (U:=2238287425110363) (V:=2251799813685248) (g:=10) mem5 (by decide) (by decide +kernel) (by decide +kernel)
  have hp6 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem6 := st5.demand hp6 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp6)
  exact st5.fresh _ mem6 (by decide +kernel)

private def rule59_3 : Tree := (.force 2833 (.force 13 (.force 7 (.force 109 (.force 5 (.force 11 (.force 37171 (.force 9293 (.force 1549 (.clash 5))))))))))
private theorem rule59_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 576460752303423489 1152921504606846976 1 0 rule59_3=true := by decide +kernel

private def rule59_5 : Tree := (.force 3 (.force 2833 (.force 13 (.force 7 (.force 109 (.force 11 (.clash 3)))))))
private theorem rule59_5_ok : checkWith HighOddComponentPrimes.test 7 5 25 576460752303423489 1152921504606846976 1 0 rule59_5=true := by decide +kernel

private def rule59_7 : Tree := (.force 3 (.force 2833 (.force 13 (.force 109 (.force 5 (.clash 3))))))
private theorem rule59_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 576460752303423489 1152921504606846976 1 0 rule59_7=true := by decide +kernel

private def rule59_13 : Tree := (.force 3 (.force 2833 (.force 109 (.force 5 (.clash 3)))))
private theorem rule59_13_ok : checkWith HighOddComponentPrimes.test 5 13 169 576460752303423489 1152921504606846976 1 0 rule59_13=true := by decide +kernel

private def rule59_109 : Tree := (.force 3 (.force 2833 (.force 13 (.force 7 (.force 37171 (.force 9293 (.clash 3)))))))
private theorem rule59_109_ok : checkWith HighOddComponentPrimes.test 7 109 11881 576460752303423489 1152921504606846976 1 0 rule59_109=true := by decide +kernel

private def rule59_2833 : Tree := (.force 3 (.force 37171 (.force 9293 (.clash 3))))
private theorem rule59_2833_ok : checkWith HighOddComponentPrimes.test 4 2833 8025889 576460752303423489 1152921504606846976 1 0 rule59_2833=true := by decide +kernel

theorem bound59 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 576460752303423489 1152921504606846976 1 S) : 2^59*r^b≤200000000 := by
  have cases := restrict59 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule59_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule59_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule59_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule59_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 109) big) rule59_109_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 2833) big) rule59_2833_ok).elim

private theorem restrict60 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1152921504606846977 2305843009213693952 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=610370208321271929) (V:=1152921504606846976) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=203456736107090643) (V:=288230376151711744) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule60_3 : Tree := (.force 17 (.force 241 (.force 11 (.clash 11))))
private theorem rule60_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 1152921504606846977 2305843009213693952 1 0 rule60_3=true := by decide +kernel

private def rule60_17 : Tree := (.force 241 (.force 11 (.force 3 (.clash 11))))
private theorem rule60_17_ok : checkWith HighOddComponentPrimes.test 4 17 289 1152921504606846977 2305843009213693952 1 0 rule60_17=true := by decide +kernel

theorem bound60 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1152921504606846977 2305843009213693952 1 S) : 2^60*r^b≤200000000 := by
  have cases := restrict60 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule60_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule60_17_ok).elim

end OddComponent51To60

#print axioms OddComponent51To60.bound51
#print axioms OddComponent51To60.bound52
#print axioms OddComponent51To60.bound53
#print axioms OddComponent51To60.bound54
#print axioms OddComponent51To60.bound55
#print axioms OddComponent51To60.bound56
#print axioms OddComponent51To60.bound57
#print axioms OddComponent51To60.bound58
#print axioms OddComponent51To60.bound59
#print axioms OddComponent51To60.bound60
