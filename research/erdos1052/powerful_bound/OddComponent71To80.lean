import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 71 to 80. -/
namespace OddComponent71To80
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict71 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2361183241434822606849 4722366482869645213696 1 S) : r∈([3,14102411,56409643] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,14102411,56409643] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=787061080478274202283) (V:=1180591620717411303424) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 56409643 := HighOddComponentPrimes.prime56409643
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=196765273607718087691) (V:=295147905179352825856) (g:=225638572) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 14102411 := HighOddComponentPrimes.prime14102411
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=49191321890079059043) (V:=73786976294838206464) (g:=56409644) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule71_3 : Tree := (.force 56409643 (.force 14102411 (.force 131 (.force 11 (.force 8971 (.force 2243 (.clash 11)))))))
private theorem rule71_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 2361183241434822606849 4722366482869645213696 1 0 rule71_3=true := by decide +kernel

private def rule71_14102411 : Tree := (.force 3 (.force 56409643 (.force 13952598148481 (.clash 3))))
private theorem rule71_14102411_ok : checkWith HighOddComponentPrimes.test 4 14102411 198877996012921 2361183241434822606849 4722366482869645213696 1 0 rule71_14102411=true := by decide +kernel

private def rule71_56409643 : Tree := (.force 3 (.force 13952598148481 (.clash 3)))
private theorem rule71_56409643_ok : checkWith HighOddComponentPrimes.test 3 56409643 3182047823387449 2361183241434822606849 4722366482869645213696 1 0 rule71_56409643=true := by decide +kernel

theorem bound71 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2361183241434822606849 4722366482869645213696 1 S) : 2^71*r^b≤200000000 := by
  have cases := restrict71 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule71_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 14102411) big) rule71_14102411_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 56409643) big) rule71_56409643_ok).elim

private theorem restrict72 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4722366482869645213697 9444732965739290427392 1 S) : r∈([7,97] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([7,97] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 97 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2385525336707346551249) (V:=4722366482869645213696) (g:=194) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=340789333815335221607) (V:=590295810358705651712) (g:=56) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule72_7 : Tree := (.force 97 (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3))))))
private theorem rule72_7_ok : checkWith HighOddComponentPrimes.test 6 7 49 4722366482869645213697 9444732965739290427392 1 0 rule72_7=true := by decide +kernel

private def rule72_97 : Tree := (.force 257 (.force 3 (.force 43 (.force 11 (.clash 3)))))
private theorem rule72_97_ok : checkWith HighOddComponentPrimes.test 5 97 9409 4722366482869645213697 9444732965739290427392 1 0 rule72_97=true := by decide +kernel

theorem bound72 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4722366482869645213697 9444732965739290427392 1 S) : 2^72*r^b≤200000000 := by
  have cases := restrict72 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule72_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 97) big) rule72_97_ok).elim

private theorem restrict73 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9444732965739290427393 18889465931478580854784 1 S) : r∈([3,5,439,877,1753] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,439,877,1753] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3148244321913096809131) (V:=4722366482869645213696) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 1753 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=1575020119975918939879) (V:=2361183241434822606848) (g:=3506) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 877 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=788408019007330005253) (V:=1180591620717411303424) (g:=1754) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 439 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=98775492130758884485) (V:=147573952589676412928) (g:=3512) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=59265295278455330691) (V:=73786976294838206464) (g:=10) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule73_3 : Tree := (.force 1753 (.force 877 (.force 439 (.force 5 (.force 11 (.force 1795918038741070627 (.force 448979509685267657 (.force 24943306093625981 (.force 151 (.force 19 (.clash 5)))))))))))
private theorem rule73_3_ok : checkWith HighOddComponentPrimes.test 11 3 9 9444732965739290427393 18889465931478580854784 1 0 rule73_3=true := by decide +kernel

private def rule73_5 : Tree := (.force 3 (.force 1753 (.force 877 (.force 439 (.force 11 (.clash 3))))))
private theorem rule73_5_ok : checkWith HighOddComponentPrimes.test 6 5 25 9444732965739290427393 18889465931478580854784 1 0 rule73_5=true := by decide +kernel

private def rule73_439 : Tree := (.force 3 (.force 1753 (.force 877 (.force 1795918038741070627 (.force 448979509685267657 (.clash 3))))))
private theorem rule73_439_ok : checkWith HighOddComponentPrimes.test 6 439 192721 9444732965739290427393 18889465931478580854784 1 0 rule73_439=true := by decide +kernel

private def rule73_877 : Tree := (.force 3 (.force 1753 (.force 1795918038741070627 (.force 448979509685267657 (.clash 3)))))
private theorem rule73_877_ok : checkWith HighOddComponentPrimes.test 5 877 769129 9444732965739290427393 18889465931478580854784 1 0 rule73_877=true := by decide +kernel

private def rule73_1753 : Tree := (.force 3 (.force 1795918038741070627 (.force 448979509685267657 (.clash 3))))
private theorem rule73_1753_ok : checkWith HighOddComponentPrimes.test 4 1753 3073009 9444732965739290427393 18889465931478580854784 1 0 rule73_1753=true := by decide +kernel

theorem bound73 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9444732965739290427393 18889465931478580854784 1 S) : 2^73*r^b≤200000000 := by
  have cases := restrict73 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule73_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule73_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 439) big) rule73_439_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 877) big) rule73_877_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 1753) big) rule73_1753_ok).elim

private theorem restrict74 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 18889465931478580854785 37778931862957161709568 1 S) : r∈([3,5,149] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,149] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11333679558887148512871) (V:=18889465931478580854784) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3777893186295716170957) (V:=4722366482869645213696) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 149 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1901624087061602099475) (V:=2361183241434822606848) (g:=298) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule74_3 : Tree := (.force 5 (.force 149 (.clash 5)))
private theorem rule74_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 18889465931478580854785 37778931862957161709568 1 0 rule74_3=true := by decide +kernel

private def rule74_5 : Tree := (.force 149 (.force 3 (.force 593 (.clash 3))))
private theorem rule74_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 18889465931478580854785 37778931862957161709568 1 0 rule74_5=true := by decide +kernel

private def rule74_149 : Tree := (.force 5 (.force 3 (.force 593 (.clash 3))))
private theorem rule74_149_ok : checkWith HighOddComponentPrimes.test 4 149 22201 18889465931478580854785 37778931862957161709568 1 0 rule74_149=true := by decide +kernel

theorem bound74 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 18889465931478580854785 37778931862957161709568 1 S) : 2^74*r^b≤200000000 := by
  have cases := restrict74 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule74_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule74_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 149) big) rule74_149_ok).elim

private theorem restrict75 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 37778931862957161709569 75557863725914323419136 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=12592977287652387236523) (V:=18889465931478580854784) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule75_3 : Tree := (.force 11 (.force 251 (.force 7 (.force 331 (.force 83 (.clash 7))))))
private theorem rule75_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 37778931862957161709569 75557863725914323419136 1 0 rule75_3=true := by decide +kernel

theorem bound75 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 37778931862957161709569 75557863725914323419136 1 S) : 2^75*r^b≤200000000 := by
  have cases := restrict75 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule75_3_ok).elim

private theorem restrict76 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 75557863725914323419137 151115727451828646838272 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=40001221972542877104249) (V:=75557863725914323419136) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13333740657514292368083) (V:=18889465931478580854784) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule76_3 : Tree := (.force 17 (.force 1217 (.force 7 (.force 29 (.force 5 (.force 148961 (.force 11 (.force 37 (.force 19 (.clash 5))))))))))
private theorem rule76_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 75557863725914323419137 151115727451828646838272 1 0 rule76_3=true := by decide +kernel

private def rule76_17 : Tree := (.force 1217 (.force 3 (.force 7 (.force 29 (.clash 3)))))
private theorem rule76_17_ok : checkWith HighOddComponentPrimes.test 5 17 289 75557863725914323419137 151115727451828646838272 1 0 rule76_17=true := by decide +kernel

theorem bound76 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 75557863725914323419137 151115727451828646838272 1 S) : 2^76*r^b≤200000000 := by
  have cases := restrict76 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule76_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule76_17_ok).elim

private theorem restrict77 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 151115727451828646838273 302231454903657293676544 1 S) : r∈([3,11,43] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=50371909150609548946091) (V:=75557863725914323419136) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=12885837224574535776907) (V:=18889465931478580854784) (g:=172) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3514319243065782484611) (V:=4722366482869645213696) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule77_3 : Tree := (.force 43 (.force 11 (.force 617 (.force 103 (.force 13 (.force 7 (.force 683 (.force 19 (.force 5 (.force 78233 (.clash 13)))))))))))
private theorem rule77_3_ok : checkWith HighOddComponentPrimes.test 11 3 9 151115727451828646838273 302231454903657293676544 1 0 rule77_3=true := by decide +kernel

private def rule77_11 : Tree := (.force 3 (.force 43 (.force 617 (.clash 3))))
private theorem rule77_11_ok : checkWith HighOddComponentPrimes.test 4 11 121 151115727451828646838273 302231454903657293676544 1 0 rule77_11=true := by decide +kernel

private def rule77_43 : Tree := (.force 3 (.force 617 (.clash 3)))
private theorem rule77_43_ok : checkWith HighOddComponentPrimes.test 3 43 1849 151115727451828646838273 302231454903657293676544 1 0 rule77_43=true := by decide +kernel

theorem bound77 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 151115727451828646838273 302231454903657293676544 1 S) : 2^77*r^b≤200000000 := by
  have cases := restrict77 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule77_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule77_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule77_43_ok).elim

private theorem restrict78 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 302231454903657293676545 604462909807314587353088 1 S) : r∈([3,5,7,13] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,7,13] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=181338872942194376205927) (V:=302231454903657293676544) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=60446290980731458735309) (V:=75557863725914323419136) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=32548002835778477780551) (V:=37778931862957161709568) (g:=26) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=4649714690825496825793) (V:=4722366482869645213696) (g:=56) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 13 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule78_3 : Tree := (.force 5 (.force 13 (.force 7 (.clash 13))))
private theorem rule78_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 302231454903657293676545 604462909807314587353088 1 0 rule78_3=true := by decide +kernel

private def rule78_5 : Tree := (.force 13 (.force 7 (.clash 13)))
private theorem rule78_5_ok : checkWith HighOddComponentPrimes.test 3 5 25 302231454903657293676545 604462909807314587353088 1 0 rule78_5=true := by decide +kernel

private def rule78_7 : Tree := (.force 5 (.force 3 (.force 13 (.clash 13))))
private theorem rule78_7_ok : checkWith HighOddComponentPrimes.test 4 7 49 302231454903657293676545 604462909807314587353088 1 0 rule78_7=true := by decide +kernel

private def rule78_13 : Tree := (.force 5 (.force 3 (.force 53 (.clash 3))))
private theorem rule78_13_ok : checkWith HighOddComponentPrimes.test 4 13 169 302231454903657293676545 604462909807314587353088 1 0 rule78_13=true := by decide +kernel

theorem bound78 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 302231454903657293676545 604462909807314587353088 1 S) : 2^78*r^b≤200000000 := by
  have cases := restrict78 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule78_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule78_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule78_7_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 13) big) rule78_13_ok).elim

private theorem restrict79 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 604462909807314587353089 1208925819614629174706176 1 S) : r∈([3,11,43,201487636602438195784363] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,201487636602438195784363] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=201487636602438195784363) (V:=302231454903657293676544) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 201487636602438195784363 := HighOddComponentPrimes.prime201487636602438195784363
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=50371909150609548946091) (V:=75557863725914323419136) (g:=805950546409752783137452) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=12885837224574535776907) (V:=18889465931478580854784) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=3514319243065782484611) (V:=4722366482869645213696) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule79_3 : Tree := (.force 201487636602438195784363 (.force 43 (.force 11 (.force 617 (.force 103 (.force 13 (.force 7 (.force 683 (.force 19 (.force 5 (.force 78233 (.clash 13))))))))))))
private theorem rule79_3_ok : checkWith HighOddComponentPrimes.test 12 3 9 604462909807314587353089 1208925819614629174706176 1 0 rule79_3=true := by decide +kernel

private def rule79_11 : Tree := (.force 3 (.force 201487636602438195784363 (.force 43 (.force 617 (.clash 3)))))
private theorem rule79_11_ok : checkWith HighOddComponentPrimes.test 5 11 121 604462909807314587353089 1208925819614629174706176 1 0 rule79_11=true := by decide +kernel

private def rule79_43 : Tree := (.force 3 (.force 201487636602438195784363 (.force 617 (.clash 3))))
private theorem rule79_43_ok : checkWith HighOddComponentPrimes.test 4 43 1849 604462909807314587353089 1208925819614629174706176 1 0 rule79_43=true := by decide +kernel

private def branch0 : Tree := .branch 57 431 [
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
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211))]

private def branch1 : Tree := .branch 64 457 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch0),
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
  (433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3)),(449,(.clash 3))]

private def branch2 : Tree := .branch 60 423 [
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
  (409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211))]

private def branch3 : Tree := .branch 67 447 [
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
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),
  (379,(.clash 5)),(383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),
  (401,(.clash 3)),(409,(.clash 5)),(419,(.clash 3)),(421,(.clash 211)),
  (431,(.clash 3)),(433,(.clash 7)),(439,(.clash 5)),(443,(.clash 3))]

private def branch4 : Tree := .branch 58 390 [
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
  (383,(.clash 3)),(389,(.clash 3))]

private def branch5 : Tree := .branch 65 416 [
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch4),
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
  (409,(.clash 5))]

private def branch6 : Tree := .branch 61 386 [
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
  (383,(.clash 3))]

private def branch7 : Tree := .branch 68 409 [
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
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),(353,(.clash 3)),
  (359,(.clash 3)),(367,(.clash 23)),(373,(.clash 11)),(379,(.clash 5)),
  (383,(.clash 3)),(389,(.clash 3)),(397,(.clash 199)),(401,(.clash 3))]

private def branch8 : Tree := .branch 63 349 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13)),(347,(.clash 3))]

private def branch9 : Tree := .branch 70 372 [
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
  (359,(.clash 3)),(367,(.clash 23))]

private def branch10 : Tree := .branch 66 347 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.clash 7)),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),(307,(.clash 7)),
  (311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),(331,(.clash 83)),
  (337,(.clash 13))]

private def branch11 : Tree := .branch 73 369 [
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
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3)),
  (307,(.clash 7)),(311,(.clash 3)),(313,(.clash 157)),(317,(.clash 3)),
  (331,(.clash 83)),(337,(.clash 13)),(347,(.clash 3)),(349,(.clash 5)),
  (353,(.clash 3)),(359,(.clash 3)),(367,(.clash 23))]

private def branch12 : Tree := .branch 56 265 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3))]

private def branch13 : Tree := .branch 61 282 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch12),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3))]

private def branch14 : Tree := .branch 63 287 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),(281,(.clash 3)),
  (283,(.clash 71))]

private def branch15 : Tree := .branch 68 304 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch13),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),
  (211,(.clash 53)),(223,branch14),(227,(.clash 3)),(229,(.clash 5)),
  (233,(.clash 3)),(239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),
  (257,(.clash 3)),(263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),
  (277,(.clash 139)),(281,(.clash 3)),(283,(.clash 71)),(293,(.clash 3))]

private def branch16 : Tree := .branch 57 250 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11))]

private def branch17 : Tree := .branch 62 267 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch16),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3))]

private def branch18 : Tree := .branch 64 272 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17))]

private def branch19 : Tree := .branch 69 287 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch15),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch17),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,branch18),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),
  (263,(.clash 3)),(269,(.clash 3)),(271,(.clash 17)),(277,(.clash 139)),
  (281,(.clash 3)),(283,(.clash 71))]

private def branch20 : Tree := .branch 67 254 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),
  (193,(.clash 97)),(197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),
  (223,(.branch 62 239 [(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3))])),(227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),
  (239,(.clash 3)),(241,(.clash 11)),(251,(.clash 3))]

private def branch21 : Tree := .branch 69 258 [
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3))]

private def branch22 : Tree := .branch 74 272 [
  (11,(.clash 3)),(13,branch11),(17,(.clash 3)),(19,(.clash 5)),
  (23,(.clash 3)),(29,(.clash 3)),(31,branch19),(37,(.clash 19)),
  (41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),(53,(.clash 3)),
  (59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),(71,(.clash 3)),
  (73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),(89,(.clash 3)),
  (97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),(107,(.clash 3)),
  (109,(.clash 5)),(113,(.clash 3)),(127,branch20),(131,(.clash 3)),
  (137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),(151,(.clash 19)),
  (157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),(173,(.clash 3)),
  (179,(.clash 3)),(181,(.clash 13)),(191,(.clash 3)),(193,(.clash 97)),
  (197,(.clash 3)),(199,(.clash 5)),(211,(.clash 53)),(223,branch21),
  (227,(.clash 3)),(229,(.clash 5)),(233,(.clash 3)),(239,(.clash 3)),
  (241,(.clash 11)),(251,(.clash 3)),(257,(.clash 3)),(263,(.clash 3)),
  (269,(.clash 3)),(271,(.clash 17))]

private def branch23 : Tree := .branch 64 183 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7))]

private def branch24 : Tree := .branch 71 199 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch23),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),
  (191,(.clash 3)),(193,(.clash 97)),(197,(.clash 3))]

private def branch25 : Tree := .branch 65 178 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3))]

private def branch26 : Tree := .branch 72 193 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch24),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),(103,(.clash 13)),
  (107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),(127,branch25),
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7)),(191,(.clash 3))]

private def branch27 : Tree := .branch 70 176 [
  (131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),(149,(.clash 3)),
  (151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),(167,(.clash 3)),
  (173,(.clash 3))]

private def branch28 : Tree := .branch 77 190 [
  (5,(.clash 3)),(7,branch22),(11,(.clash 3)),(13,(.clash 7)),
  (17,(.clash 3)),(19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),
  (31,branch26),(37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),
  (47,(.clash 3)),(53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3)),(89,(.clash 3)),(97,(.clash 7)),(101,(.clash 3)),
  (103,(.clash 13)),(107,(.clash 3)),(109,(.clash 5)),(113,(.clash 3)),
  (127,branch27),(131,(.clash 3)),(137,(.clash 3)),(139,(.clash 5)),
  (149,(.clash 3)),(151,(.clash 19)),(157,(.clash 79)),(163,(.clash 41)),
  (167,(.clash 3)),(173,(.clash 3)),(179,(.clash 3)),(181,(.clash 7))]

private def rule79_201487636602438195784363 : Tree := (.force 3 branch28)
private theorem rule79_201487636602438195784363_ok : checkWith HighOddComponentPrimes.test 9 201487636602438195784363 40597267703636192172324713011654485504795315769 604462909807314587353089 1208925819614629174706176 1 0 rule79_201487636602438195784363=true := by decide +kernel

theorem bound79 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 604462909807314587353089 1208925819614629174706176 1 S) : 2^79*r^b≤200000000 := by
  have cases := restrict79 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule79_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule79_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule79_43_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 201487636602438195784363) big) rule79_201487636602438195784363_ok).elim

private theorem restrict80 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1208925819614629174706177 2417851639229258349412352 1 S) : r∈([3,65537] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,65537] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 65537 := HighOddComponentPrimes.prime65537
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=604472133038616101224449) (V:=1208925819614629174706176) (g:=131074) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=201490711012872033741483) (V:=302231454903657293676544) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule80_3 : Tree := (.force 65537 (.force 11 (.force 331 (.force 83 (.force 7 (.force 414721 (.clash 7)))))))
private theorem rule80_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 1208925819614629174706177 2417851639229258349412352 1 0 rule80_3=true := by decide +kernel

private def rule80_65537 : Tree := (.force 414721 (.force 7 (.force 11 (.force 3 (.force 2693 (.clash 3))))))
private theorem rule80_65537_ok : checkWith HighOddComponentPrimes.test 6 65537 4295098369 1208925819614629174706177 2417851639229258349412352 1 0 rule80_65537=true := by decide +kernel

theorem bound80 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1208925819614629174706177 2417851639229258349412352 1 S) : 2^80*r^b≤200000000 := by
  have cases := restrict80 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule80_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 65537) big) rule80_65537_ok).elim

end OddComponent71To80

#print axioms OddComponent71To80.bound71
#print axioms OddComponent71To80.bound72
#print axioms OddComponent71To80.bound73
#print axioms OddComponent71To80.bound74
#print axioms OddComponent71To80.bound75
#print axioms OddComponent71To80.bound76
#print axioms OddComponent71To80.bound77
#print axioms OddComponent71To80.bound78
#print axioms OddComponent71To80.bound79
#print axioms OddComponent71To80.bound80
