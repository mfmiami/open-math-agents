import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 111 to 120. -/
namespace OddComponent111To120
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict111 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2596148429267413814265248164610049 5192296858534827628530496329220096 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=865382809755804604755082721536683) (V:=1298074214633706907132624082305024) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule111_3 : Tree := (.force 1777 (.force 7 (.force 127 (.force 3331 (.clash 7)))))
private theorem rule111_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 2596148429267413814265248164610049 5192296858534827628530496329220096 1 0 rule111_3=true := by decide +kernel

theorem bound111 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2596148429267413814265248164610049 5192296858534827628530496329220096 1 S) : 2^111*r^b≤200000000 := by
  have cases := restrict111 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule111_3_ok).elim

private theorem restrict112 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 5192296858534827628530496329220097 10384593717069655257060992658440192 1 S) : r∈([3,449] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,449] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 449 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2601930497038610726991896824219425) (V:=5192296858534827628530496329220096) (g:=898) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=867310165679536908997298941406475) (V:=1298074214633706907132624082305024) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule112_3 : Tree := (.force 449 (.force 5 (.clash 5)))
private theorem rule112_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 5192296858534827628530496329220097 10384593717069655257060992658440192 1 0 rule112_3=true := by decide +kernel

private def rule112_449 : Tree := (.force 2689 (.force 5 (.force 3 (.force 269 (.clash 3)))))
private theorem rule112_449_ok : checkWith HighOddComponentPrimes.test 5 449 201601 5192296858534827628530496329220097 10384593717069655257060992658440192 1 0 rule112_449=true := by decide +kernel

theorem bound112 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 5192296858534827628530496329220097 10384593717069655257060992658440192 1 S) : 2^112*r^b≤200000000 := by
  have cases := restrict112 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule112_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 449) big) rule112_449_ok).elim

private theorem restrict113 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 10384593717069655257060992658440193 20769187434139310514121985316880384 1 S) : r∈([3,227] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,227] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3461531239023218419020330886146731) (V:=5192296858534827628530496329220096) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 227 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=869195068829618721956646962600721) (V:=1298074214633706907132624082305024) (g:=908) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule113_3 : Tree := (.force 227 (.force 19 (.force 5 (.force 48817 (.force 7 (.force 11 (.force 317 (.force 53 (.force 636190001 (.clash 7))))))))))
private theorem rule113_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 10384593717069655257060992658440193 20769187434139310514121985316880384 1 0 rule113_3=true := by decide +kernel

private def rule113_227 : Tree := (.force 3 (.force 48817 (.force 7 (.force 11 (.clash 3)))))
private theorem rule113_227_ok : checkWith HighOddComponentPrimes.test 5 227 51529 10384593717069655257060992658440193 20769187434139310514121985316880384 1 0 rule113_227=true := by decide +kernel

theorem bound113 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 10384593717069655257060992658440193 20769187434139310514121985316880384 1 S) : 2^113*r^b≤200000000 := by
  have cases := restrict113 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule113_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 227) big) rule113_227_ok).elim

private theorem restrict114 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 20769187434139310514121985316880385 41538374868278621028243970633760768 1 S) : r∈([3,5,7,13,229] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,229] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=12461512460483586308473191190128231) (V:=20769187434139310514121985316880384) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=4153837486827862102824397063376077) (V:=5192296858534827628530496329220096) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=2236681723676541132290059957202503) (V:=2596148429267413814265248164610048) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=319525960525220161755722851028929) (V:=324518553658426726783156020576256) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 229 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=160460635198254666383878287634615) (V:=162259276829213363391578010288128) (g:=458) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule114_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 229 (.clash 5)))))
private theorem rule114_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 20769187434139310514121985316880385 41538374868278621028243970633760768 1 0 rule114_3=true := by decide +kernel

private def rule114_5 : Tree := (.force 13 (.force 7 (.force 229 (.force 23 (.force 3 (.force 457 (.clash 229)))))))
private theorem rule114_5_ok : checkWith HighOddComponentPrimes.test 7 5 25 20769187434139310514121985316880385 41538374868278621028243970633760768 1 0 rule114_5=true := by decide +kernel

private def rule114_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 229 (.clash 5)))))
private theorem rule114_7_ok : checkWith HighOddComponentPrimes.test 5 7 49 20769187434139310514121985316880385 41538374868278621028243970633760768 1 0 rule114_7=true := by decide +kernel

private def rule114_13 : Tree := (.force 5 (.force 3 (.force 229 (.clash 5))))
private theorem rule114_13_ok : checkWith HighOddComponentPrimes.test 4 13 169 20769187434139310514121985316880385 41538374868278621028243970633760768 1 0 rule114_13=true := by decide +kernel

private def rule114_229 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 457 (.force 131101 (.force 65551 (.force 17 .high))))))))
private theorem rule114_229_ok : checkWith HighOddComponentPrimes.test 9 229 52441 20769187434139310514121985316880385 41538374868278621028243970633760768 1 0 rule114_229=true := by decide +kernel

theorem bound114 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 20769187434139310514121985316880385 41538374868278621028243970633760768 1 S) : 2^114*r^b≤200000000 := by
  have cases := restrict114 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule114_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule114_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule114_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule114_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 229) big) rule114_229_ok).elim

private theorem restrict115 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 41538374868278621028243970633760769 83076749736557242056487941267521536 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=13846124956092873676081323544586923) (V:=20769187434139310514121985316880384) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3776215897116238275294906421250979) (V:=5192296858534827628530496329220096) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule115_3 : Tree := (.force 11 (.force 691 (.force 173 (.force 29 (.force 5 (.force 2796203 (.force 43 (.clash 11))))))))
private theorem rule115_3_ok : checkWith HighOddComponentPrimes.test 8 3 9 41538374868278621028243970633760769 83076749736557242056487941267521536 1 0 rule115_3=true := by decide +kernel

private def rule115_11 : Tree := (.force 3 (.force 691 (.force 173 (.clash 3))))
private theorem rule115_11_ok : checkWith HighOddComponentPrimes.test 4 11 121 41538374868278621028243970633760769 83076749736557242056487941267521536 1 0 rule115_11=true := by decide +kernel

theorem bound115 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 41538374868278621028243970633760769 83076749736557242056487941267521536 1 S) : 2^115*r^b≤200000000 := by
  have cases := restrict115 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule115_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule115_11_ok).elim

private theorem restrict116 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 83076749736557242056487941267521537 166153499473114484112975882535043072 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=43981808684059716382846557141629049) (V:=83076749736557242056487941267521536) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=14660602894686572127615519047209683) (V:=20769187434139310514121985316880384) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule116_3 : Tree := (.force 17 (.force 59393 (.force 19 (.force 5 (.force 521 (.force 29 (.clash 5)))))))
private theorem rule116_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 83076749736557242056487941267521537 166153499473114484112975882535043072 1 0 rule116_3=true := by decide +kernel

private def rule116_17 : Tree := (.force 59393 (.force 3 (.force 19 (.force 5 (.clash 3)))))
private theorem rule116_17_ok : checkWith HighOddComponentPrimes.test 5 17 289 83076749736557242056487941267521537 166153499473114484112975882535043072 1 0 rule116_17=true := by decide +kernel

theorem bound116 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 83076749736557242056487941267521537 166153499473114484112975882535043072 1 S) : 2^116*r^b≤200000000 := by
  have cases := restrict116 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule116_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule116_17_ok).elim

private theorem restrict117 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 166153499473114484112975882535043073 332306998946228968225951765070086144 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=55384499824371494704325294178347691) (V:=83076749736557242056487941267521536) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule117_3 : Tree := (.force 19 (.force 5 (.force 2731 (.force 683 (.clash 19)))))
private theorem rule117_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 166153499473114484112975882535043073 332306998946228968225951765070086144 1 0 rule117_3=true := by decide +kernel

theorem bound117 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 166153499473114484112975882535043073 332306998946228968225951765070086144 1 S) : 2^117*r^b≤200000000 := by
  have cases := restrict117 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule117_3_ok).elim

private theorem restrict118 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 332306998946228968225951765070086145 664613997892457936451903530140172288 1 S) : r∈([3,5,1181] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,1181] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=199384199367737380935571059042051687) (V:=332306998946228968225951765070086144) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=66461399789245793645190353014017229) (V:=83076749736557242056487941267521536) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 1181 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=33258837659139935685273072507437919) (V:=41538374868278621028243970633760768) (g:=2362) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule118_3 : Tree := (.force 5 (.force 1181 (.force 197 (.force 11 (.force 3541 (.force 7 (.clash 11)))))))
private theorem rule118_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 332306998946228968225951765070086145 664613997892457936451903530140172288 1 0 rule118_3=true := by decide +kernel

private def rule118_5 : Tree := (.force 1181 (.force 3 (.force 197 (.clash 3))))
private theorem rule118_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 332306998946228968225951765070086145 664613997892457936451903530140172288 1 0 rule118_5=true := by decide +kernel

private def rule118_1181 : Tree := (.force 5 (.force 3 (.force 3541 (.force 7 (.force 11 (.clash 3))))))
private theorem rule118_1181_ok : checkWith HighOddComponentPrimes.test 6 1181 1394761 332306998946228968225951765070086145 664613997892457936451903530140172288 1 0 rule118_1181=true := by decide +kernel

theorem bound118 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 332306998946228968225951765070086145 664613997892457936451903530140172288 1 S) : 2^118*r^b≤200000000 := by
  have cases := restrict118 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule118_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule118_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 1181) big) rule118_1181_ok).elim

private theorem restrict119 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 664613997892457936451903530140172289 1329227995784915872903807060280344576 1 S) : r∈([3,11,43] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=221537999297485978817301176713390763) (V:=332306998946228968225951765070086144) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=56672511448194087604425882415053451) (V:=83076749736557242056487941267521536) (g:=172) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=15456139485871114801207058840469123) (V:=20769187434139310514121985316880384) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule119_3 : Tree := (.force 43 (.force 11 (.force 43691 (.clash 11))))
private theorem rule119_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 664613997892457936451903530140172289 1329227995784915872903807060280344576 1 0 rule119_3=true := by decide +kernel

private def rule119_11 : Tree := (.force 3 (.force 43 (.force 43691 (.clash 3))))
private theorem rule119_11_ok : checkWith HighOddComponentPrimes.test 4 11 121 664613997892457936451903530140172289 1329227995784915872903807060280344576 1 0 rule119_11=true := by decide +kernel

private def rule119_43 : Tree := (.force 3 (.force 43691 (.clash 3)))
private theorem rule119_43_ok : checkWith HighOddComponentPrimes.test 3 43 1849 664613997892457936451903530140172289 1329227995784915872903807060280344576 1 0 rule119_43=true := by decide +kernel

theorem bound119 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 664613997892457936451903530140172289 1329227995784915872903807060280344576 1 S) : 2^119*r^b≤200000000 := by
  have cases := restrict119 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule119_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule119_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule119_43_ok).elim

private theorem restrict120 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1329227995784915872903807060280344577 2658455991569831745807614120560689152 1 S) : r∈([7,97] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([7,97] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 97 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=671465688592380183219448927358112209) (V:=1329227995784915872903807060280344576) (g:=194) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=95923669798911454745635561051158887) (V:=166153499473114484112975882535043072) (g:=56) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule120_7 : Tree := (.force 97 (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3))))))
private theorem rule120_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 1329227995784915872903807060280344577 2658455991569831745807614120560689152 1 0 rule120_7=true := by decide +kernel

private def rule120_97 : Tree := (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3)))))
private theorem rule120_97_ok : checkWith HighOddComponentPrimes.test 5 97 9409 1329227995784915872903807060280344577 2658455991569831745807614120560689152 1 0 rule120_97=true := by decide +kernel

theorem bound120 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1329227995784915872903807060280344577 2658455991569831745807614120560689152 1 S) : 2^120*r^b≤200000000 := by
  have cases := restrict120 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule120_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 97) big) rule120_97_ok).elim

end OddComponent111To120

#print axioms OddComponent111To120.bound111
#print axioms OddComponent111To120.bound112
#print axioms OddComponent111To120.bound113
#print axioms OddComponent111To120.bound114
#print axioms OddComponent111To120.bound115
#print axioms OddComponent111To120.bound116
#print axioms OddComponent111To120.bound117
#print axioms OddComponent111To120.bound118
#print axioms OddComponent111To120.bound119
#print axioms OddComponent111To120.bound120
