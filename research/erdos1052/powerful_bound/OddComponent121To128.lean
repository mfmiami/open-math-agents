import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 121 to 128. -/
namespace OddComponent121To128
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict121 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2658455991569831745807614120560689153 5316911983139663491615228241121378304 1 S) : r∈([3,683] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,683] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=886151997189943915269204706853563051) (V:=1329227995784915872903807060280344576) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 683 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=221862359472152868976623726020438187) (V:=332306998946228968225951765070086144) (g:=2732) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule121_3 : Tree := (.force 683 (.force 19 (.force 5 (.force 117371 (.force 9781 (.force 67 (.force 17 (.force 73 (.force 37 (.clash 19))))))))))
private theorem rule121_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 2658455991569831745807614120560689153 5316911983139663491615228241121378304 1 0 rule121_3=true := by decide +kernel

private def rule121_683 : Tree := (.force 3 (.force 117371 (.clash 3)))
private theorem rule121_683_ok : checkWith HighOddComponentPrimes.test 3 683 466489 2658455991569831745807614120560689153 5316911983139663491615228241121378304 1 0 rule121_683=true := by decide +kernel

theorem bound121 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2658455991569831745807614120560689153 5316911983139663491615228241121378304 1 S) : 2^121*r^b≤200000000 := by
  have cases := restrict121 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule121_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 683) big) rule121_683_ok).elim

private theorem restrict122 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 S) : r∈([3,5,23,367,733] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,23,367,733] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3190147189883798094969136944672826983) (V:=5316911983139663491615228241121378304) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1063382396627932698323045648224275661) (V:=1329227995784915872903807060280344576) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 733 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=532416561476741200933912350475183039) (V:=664613997892457936451903530140172288) (g:=1466) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 367 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=33366705487643181529918212700079591) (V:=41538374868278621028243970633760768) (g:=5872) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 23 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=4352178976649110634337158178271251) (V:=5192296858534827628530496329220096) (g:=184) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule122_3 : Tree := (.force 5 (.force 733 (.force 367 (.force 23 (.force 1709 (.clash 5))))))
private theorem rule122_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 0 rule122_3=true := by decide +kernel

private def rule122_5 : Tree := (.force 733 (.force 367 (.force 23 (.force 3 (.force 1709 (.clash 3))))))
private theorem rule122_5_ok : checkWith HighOddComponentPrimes.test 6 5 25 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 0 rule122_5=true := by decide +kernel

private def rule122_23 : Tree := (.force 5 (.force 3 (.force 733 (.force 367 (.force 1709 (.clash 3))))))
private theorem rule122_23_ok : checkWith HighOddComponentPrimes.test 6 23 529 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 0 rule122_23=true := by decide +kernel

private def rule122_367 : Tree := (.force 5 (.force 3 (.force 733 (.force 1709 (.clash 3)))))
private theorem rule122_367_ok : checkWith HighOddComponentPrimes.test 5 367 134689 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 0 rule122_367=true := by decide +kernel

private def rule122_733 : Tree := (.force 5 (.force 3 (.force 1709 (.clash 3))))
private theorem rule122_733_ok : checkWith HighOddComponentPrimes.test 4 733 537289 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 0 rule122_733=true := by decide +kernel

theorem bound122 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 5316911983139663491615228241121378305 10633823966279326983230456482242756608 1 S) : 2^122*r^b≤200000000 := by
  have cases := restrict122 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule122_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule122_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 23) big) rule122_23_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 367) big) rule122_367_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 733) big) rule122_733_ok).elim

private theorem restrict123 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 10633823966279326983230456482242756609 21267647932558653966460912964485513216 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3544607988759775661076818827414252203) (V:=5316911983139663491615228241121378304) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule123_3 : Tree := (.force 83 (.force 7 (.force 739 (.force 5 (.force 37 (.force 19 (.clash 5)))))))
private theorem rule123_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 10633823966279326983230456482242756609 21267647932558653966460912964485513216 1 0 rule123_3=true := by decide +kernel

theorem bound123 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 10633823966279326983230456482242756609 21267647932558653966460912964485513216 1 S) : 2^123*r^b≤200000000 := by
  have cases := restrict123 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule123_3_ok).elim

private theorem restrict124 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 21267647932558653966460912964485513217 42535295865117307932921825928971026432 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11259343023119287394008718628257036409) (V:=21267647932558653966460912964485513216) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3753114341039762464669572876085678803) (V:=5316911983139663491615228241121378304) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule124_3 : Tree := (.force 17 (.force 290657 (.force 193 (.force 97 (.force 7 (.clash 7))))))
private theorem rule124_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 21267647932558653966460912964485513217 42535295865117307932921825928971026432 1 0 rule124_3=true := by decide +kernel

private def rule124_17 : Tree := (.force 290657 (.force 3 (.force 193 (.force 97 (.force 7 (.clash 7))))))
private theorem rule124_17_ok : checkWith HighOddComponentPrimes.test 6 17 289 21267647932558653966460912964485513217 42535295865117307932921825928971026432 1 0 rule124_17=true := by decide +kernel

theorem bound124 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 21267647932558653966460912964485513217 42535295865117307932921825928971026432 1 S) : 2^124*r^b≤200000000 := by
  have cases := restrict124 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule124_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule124_17_ok).elim

private theorem restrict125 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 42535295865117307932921825928971026433 85070591730234615865843651857942052864 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=14178431955039102644307275309657008811) (V:=21267647932558653966460912964485513216) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3866845078647027993901984175361002403) (V:=5316911983139663491615228241121378304) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule125_3 : Tree := (.force 11 (.force 251 (.force 7 (.force 4051 (.force 1013 (.force 13 (.clash 7)))))))
private theorem rule125_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 42535295865117307932921825928971026433 85070591730234615865843651857942052864 1 0 rule125_3=true := by decide +kernel

private def rule125_11 : Tree := (.force 3 (.force 251 (.clash 3)))
private theorem rule125_11_ok : checkWith HighOddComponentPrimes.test 3 11 121 42535295865117307932921825928971026433 85070591730234615865843651857942052864 1 0 rule125_11=true := by decide +kernel

theorem bound125 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 42535295865117307932921825928971026433 85070591730234615865843651857942052864 1 S) : 2^125*r^b≤200000000 := by
  have cases := restrict125 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule125_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule125_11_ok).elim

private theorem restrict126 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 S) : r∈([3,5,7,13,29] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13,29] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=51042355038140769519506191114765231719) (V:=85070591730234615865843651857942052864) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=17014118346046923173168730371588410573) (V:=21267647932558653966460912964485513216) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=9161448340179112477860085584701451847) (V:=10633823966279326983230456482242756608) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1308778334311301782551440797814493121) (V:=1329227995784915872903807060280344576) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 29 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=676954310850673335802469378179910235) (V:=664613997892457936451903530140172288) (g:=58) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  exact st4.high (by decide) (by decide +kernel)

private def rule126_3 : Tree := (.force 5 (.force 13 (.force 7 (.force 29 (.clash 5)))))
private theorem rule126_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 0 rule126_3=true := by decide +kernel

private def rule126_5 : Tree := (.force 13 (.force 7 (.force 29 (.force 3 (.force 37 (.force 19 (.force 109 (.force 11 .high))))))))
private theorem rule126_5_ok : checkWith HighOddComponentPrimes.test 9 5 25 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 0 rule126_5=true := by decide +kernel

private def rule126_7 : Tree := (.force 5 (.force 3 (.force 13 (.force 29 (.clash 3)))))
private theorem rule126_7_ok : checkWith HighOddComponentPrimes.test 5 7 49 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 0 rule126_7=true := by decide +kernel

private def rule126_13 : Tree := (.force 5 (.force 3 (.force 29 (.clash 3))))
private theorem rule126_13_ok : checkWith HighOddComponentPrimes.test 4 13 169 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 0 rule126_13=true := by decide +kernel

private def rule126_29 : Tree := (.force 5 (.force 3 (.force 13 (.force 7 (.force 37 .high)))))
private theorem rule126_29_ok : checkWith HighOddComponentPrimes.test 6 29 841 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 0 rule126_29=true := by decide +kernel

theorem bound126 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 85070591730234615865843651857942052865 170141183460469231731687303715884105728 1 S) : 2^126*r^b≤200000000 := by
  have cases := restrict126 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule126_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule126_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule126_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule126_13_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 29) big) rule126_29_ok).elim

private theorem restrict127 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 170141183460469231731687303715884105729 340282366920938463463374607431768211456 1 S) : r∈([3,11,56713727820156410577229101238628035243] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,56713727820156410577229101238628035243] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=56713727820156410577229101238628035243) (V:=85070591730234615865843651857942052864) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 56713727820156410577229101238628035243 := HighOddComponentPrimes.prime56713727820156410577229101238628035243
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=14178431955039102644307275309657008811) (V:=21267647932558653966460912964485513216) (g:=226854911280625642308916404954512140972) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3866845078647027993901984175361002403) (V:=5316911983139663491615228241121378304) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule127_3 : Tree := (.force 56713727820156410577229101238628035243 (.force 11 (.force 251 (.force 7 (.force 4051 (.force 1013 (.force 13 (.clash 7))))))))
private theorem rule127_3_ok : checkWith HighOddComponentPrimes.test 8 3 9 170141183460469231731687303715884105729 340282366920938463463374607431768211456 1 0 rule127_3=true := by decide +kernel

private def rule127_11 : Tree := (.force 3 (.force 56713727820156410577229101238628035243 (.force 251 (.clash 3))))
private theorem rule127_11_ok : checkWith HighOddComponentPrimes.test 4 11 121 170141183460469231731687303715884105729 340282366920938463463374607431768211456 1 0 rule127_11=true := by decide +kernel

private def branch0 : Tree := .branch 102 783 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),
  (601,(.clash 7)),(607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),
  (619,(.clash 5)),(631,(.clash 79)),(641,(.clash 3)),(643,(.clash 7)),
  (647,(.clash 3)),(653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),
  (673,(.clash 337)),(677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),
  (701,(.clash 3)),(709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),
  (733,(.clash 367)),(739,(.clash 5)),(743,(.clash 3)),(751,(.clash 47)),
  (757,(.clash 379)),(761,(.clash 3)),(769,(.clash 5)),(773,(.clash 3))]

private def branch1 : Tree := .branch 105 794 [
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
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 5)),
  (719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),(739,(.clash 5)),
  (743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379)),(761,(.clash 3)),
  (769,(.clash 5)),(773,(.clash 3)),(787,(.clash 197))]

private def branch2 : Tree := .branch 109 789 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),
  (601,(.clash 7)),(607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),
  (619,(.clash 5)),(631,(.clash 79)),(641,(.clash 3)),(643,(.clash 7)),
  (647,(.clash 3)),(653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),
  (673,(.clash 337)),(677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),
  (701,(.clash 3)),(709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),
  (733,(.clash 367)),(739,(.clash 5)),(743,(.clash 3)),(751,(.clash 47)),
  (757,(.clash 379)),(761,(.clash 3)),(769,(.clash 5)),(773,(.clash 3)),
  (787,(.clash 197))]

private def branch3 : Tree := .branch 112 799 [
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
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 5)),
  (719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),(739,(.clash 5)),
  (743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379)),(761,(.clash 3)),
  (769,(.clash 5)),(773,(.clash 3)),(787,(.clash 197)),(797,(.clash 3))]

private def branch4 : Tree := .branch 105 750 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),
  (601,(.clash 7)),(607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),
  (619,(.clash 5)),(631,(.clash 79)),(641,(.clash 3)),(643,(.clash 7)),
  (647,(.clash 3)),(653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),
  (673,(.clash 337)),(677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),
  (701,(.clash 3)),(709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),
  (733,(.clash 367)),(739,(.clash 5)),(743,(.clash 3))]

private def branch5 : Tree := .branch 108 761 [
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
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 5)),
  (719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),(739,(.clash 5)),
  (743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379))]

private def branch6 : Tree := .branch 112 758 [
  (491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),
  (521,(.clash 3)),(523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),
  (557,(.clash 3)),(563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),
  (577,(.clash 17)),(587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),
  (601,(.clash 7)),(607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),
  (619,(.clash 5)),(631,(.clash 79)),(641,(.clash 3)),(643,(.clash 7)),
  (647,(.clash 3)),(653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),
  (673,(.clash 337)),(677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),
  (701,(.clash 3)),(709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),
  (733,(.clash 367)),(739,(.clash 5)),(743,(.clash 3)),(751,(.clash 47)),
  (757,(.clash 379))]

private def branch7 : Tree := .branch 115 768 [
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
  (587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),
  (607,(.clash 19)),(613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),
  (631,(.clash 79)),(641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),
  (653,(.clash 3)),(659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),
  (677,(.clash 3)),(683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),
  (709,(.clash 5)),(719,(.clash 3)),(727,(.clash 7)),(733,(.clash 367)),
  (739,(.clash 5)),(743,(.clash 3)),(751,(.clash 47)),(757,(.clash 379)),
  (761,(.clash 3))]

private def branch8 : Tree := .branch 106 713 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 5))]

private def branch9 : Tree := .branch 113 722 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173)),(701,(.clash 3)),(709,(.clash 5)),
  (719,(.clash 3))]

private def branch10 : Tree := .branch 109 689 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3))]

private def branch11 : Tree := .branch 116 698 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5)),(631,(.clash 79)),
  (641,(.clash 3)),(643,(.clash 7)),(647,(.clash 3)),(653,(.clash 3)),
  (659,(.clash 3)),(661,(.clash 331)),(673,(.clash 337)),(677,(.clash 3)),
  (683,(.clash 3)),(691,(.clash 173))]

private def branch12 : Tree := .branch 111 616 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307))]

private def branch13 : Tree := .branch 118 627 [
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
  (479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),(523,(.clash 131)),
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),(607,(.clash 19)),
  (613,(.clash 307)),(617,(.clash 3)),(619,(.clash 5))]

private def branch14 : Tree := .branch 114 600 [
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
  (541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),(563,(.clash 3)),
  (569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),(587,(.clash 3)),
  (593,(.clash 3)),(599,(.clash 3))]

private def branch15 : Tree := .branch 121 612 [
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
  (467,(.clash 3)),(479,(.clash 3)),(487,(.clash 61)),(491,(.clash 3)),
  (499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3)),(521,(.clash 3)),
  (523,(.clash 131)),(541,(.clash 271)),(547,(.clash 137)),(557,(.clash 3)),
  (563,(.clash 3)),(569,(.clash 3)),(571,(.clash 11)),(577,(.clash 17)),
  (587,(.clash 3)),(593,(.clash 3)),(599,(.clash 3)),(601,(.clash 7)),
  (607,(.clash 19))]

private def branch16 : Tree := .branch 104 491 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 7)),
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),(479,(.clash 3)),
  (487,(.branch 101 482 []))]

private def branch17 : Tree := .branch 109 504 [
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
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 31)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3)),(487,(.branch 106 495 [(491,(.clash 3))])),(491,(.clash 3)),(499,(.clash 5)),
  (503,(.clash 3))]

private def branch18 : Tree := .branch 111 506 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 7)),
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),(479,(.clash 3)),
  (487,(.branch 108 497 [(491,(.clash 3))])),(491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3))]

private def branch19 : Tree := .branch 116 518 [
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
  (401,(.clash 3)),(409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 31)),(439,(.clash 5)),(443,(.clash 3)),
  (449,(.clash 3)),(457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),
  (467,(.clash 3)),(479,(.clash 3)),(487,(.branch 113 509 [(491,(.clash 3)),(499,(.clash 5)),(503,(.clash 3))])),(491,(.clash 3)),
  (499,(.clash 5)),(503,(.clash 3)),(509,(.clash 3))]

private def branch20 : Tree := .branch 105 461 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 7)),
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229))]

private def branch21 : Tree := .branch 109 474 [
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3))]

private def branch22 : Tree := .branch 110 473 [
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
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,branch21),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3))]

private def branch23 : Tree := .branch 112 475 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 7)),
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3))]

private def branch24 : Tree := .branch 116 488 [
  (439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),(457,(.clash 229)),
  (461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),(479,(.clash 3)),
  (487,(.clash 61))]

private def branch25 : Tree := .branch 117 487 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch19),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch22),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch23),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,branch24),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3)),
  (457,(.clash 229)),(461,(.clash 3)),(463,(.clash 29)),(467,(.clash 3)),
  (479,(.clash 3))]

private def branch26 : Tree := .branch 110 424 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211))]

private def branch27 : Tree := .branch 115 435 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch26),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),
  (433,(.clash 31))]

private def branch28 : Tree := .branch 117 437 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 7))]

private def branch29 : Tree := .branch 122 449 [
  (11,(.clash 3)),(13,branch15),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch25),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,branch27),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.clash 19)),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),(223,branch28),
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71)),(293,(.clash 3)),(307,(.clash 11)),(311,(.clash 3)),
  (313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),(337,(.clash 13)),
  (347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),(359,(.clash 3)),
  (367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),(383,(.clash 3)),
  (389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3)),(409,(.clash 5)),
  (419,(.clash 3)),(421,(.clash 211)),(431,(.clash 3)),(433,(.clash 31)),
  (439,(.clash 5)),(443,(.clash 3))]

private def branch30 : Tree := .branch 112 320 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3))]

private def branch31 : Tree := .branch 119 333 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch30),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83))]

private def branch32 : Tree := .branch 113 309 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7))]

private def branch33 : Tree := .branch 120 321 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch31),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch32),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3))]

private def branch34 : Tree := .branch 118 297 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch35 : Tree := .branch 125 308 [
  (5,(.clash 3)),(7,branch29),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch33),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch34),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7))]

private def rule127_56713727820156410577229101238628035243 : Tree := (.force 3 branch35)
private theorem rule127_56713727820156410577229101238628035243_ok : checkWith HighOddComponentPrimes.test 10 56713727820156410577229101238628035243 3216446923258783206210305139130219662628642059259008830369752289934450069049 170141183460469231731687303715884105729 340282366920938463463374607431768211456 1 0 rule127_56713727820156410577229101238628035243=true := by decide +kernel

theorem bound127 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 170141183460469231731687303715884105729 340282366920938463463374607431768211456 1 S) : 2^127*r^b≤200000000 := by
  have cases := restrict127 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule127_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule127_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 56713727820156410577229101238628035243) big) rule127_56713727820156410577229101238628035243_ok).elim

private theorem restrict128 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 S) : r∈([3,23,367,733,59649589127497217] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,23,367,733,59649589127497217] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 59649589127497217 := HighOddComponentPrimes.prime59649589127497217
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=170141183460469234584031904058448633089) (V:=340282366920938463463374607431768211456) (g:=119299178254994434) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=56713727820156411528010634686149544363) (V:=85070591730234615865843651857942052864) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 733 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=28395549945426197859181313683242677737) (V:=42535295865117307932921825928971026432) (g:=1466) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 367 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=1779557626007636378095831647723655553) (V:=2658455991569831745807614120560689152) (g:=5872) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 23 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=232116212087952571055978041007433333) (V:=332306998946228968225951765070086144) (g:=184) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule128_3 : Tree := (.force 59649589127497217 (.force 733 (.force 367 (.force 23 (.force 13562889751591 (.force 31 (.force 37967 (.force 7 (.force 113 (.force 19 (.force 5 (.force 1440437 (.force 240073 (.force 17 (.clash 23)))))))))))))))
private theorem rule128_3_ok : checkWith HighOddComponentPrimes.test 15 3 9 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 0 rule128_3=true := by decide +kernel

private def rule128_23 : Tree := (.force 59649589127497217 (.force 3 (.force 733 (.force 367 (.force 13562889751591 (.force 31 (.force 37967 (.clash 3))))))))
private theorem rule128_23_ok : checkWith HighOddComponentPrimes.test 8 23 529 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 0 rule128_23=true := by decide +kernel

private def rule128_367 : Tree := (.force 59649589127497217 (.force 3 (.force 733 (.force 13562889751591 (.force 31 (.force 37967 (.clash 3)))))))
private theorem rule128_367_ok : checkWith HighOddComponentPrimes.test 7 367 134689 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 0 rule128_367=true := by decide +kernel

private def rule128_733 : Tree := (.force 59649589127497217 (.force 3 (.force 13562889751591 (.force 31 (.force 37967 (.clash 3))))))
private theorem rule128_733_ok : checkWith HighOddComponentPrimes.test 6 733 537289 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 0 rule128_733=true := by decide +kernel

private def rule128_59649589127497217 : Tree := (.force 5704689200685129054721 (.force 7 (.force 407477800048937789623 (.force 59 (.force 3 (.force 5 (.clash 3)))))))
private theorem rule128_59649589127497217_ok : checkWith HighOddComponentPrimes.test 7 59649589127497217 3558073483079234201643166342745089 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 0 rule128_59649589127497217=true := by decide +kernel

theorem bound128 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 340282366920938463463374607431768211457 680564733841876926926749214863536422912 1 S) : 2^128*r^b≤200000000 := by
  have cases := restrict128 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule128_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 23) big) rule128_23_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 367) big) rule128_367_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 733) big) rule128_733_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 59649589127497217) big) rule128_59649589127497217_ok).elim

end OddComponent121To128

#print axioms OddComponent121To128.bound121
#print axioms OddComponent121To128.bound122
#print axioms OddComponent121To128.bound123
#print axioms OddComponent121To128.bound124
#print axioms OddComponent121To128.bound125
#print axioms OddComponent121To128.bound126
#print axioms OddComponent121To128.bound127
#print axioms OddComponent121To128.bound128
