import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 91 to 100. -/
namespace OddComponent91To100
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict91 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2475880078570760549798248449 4951760157141521099596496896 1 S) : r∈([3,11,43] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=825293359523586849932749483) (V:=1237940039285380274899124224) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=211121557087429194168842891) (V:=309485009821345068724781056) (g:=172) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=57578606478389780227866243) (V:=77371252455336267181195264) (g:=44) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule91_3 : Tree := (.force 43 (.force 11 (.force 2731 (.force 683 (.force 19 (.force 5 (.force 224771 (.force 18731 (.force 7 (.force 223 (.clash 7)))))))))))
private theorem rule91_3_ok : checkWith HighOddComponentPrimes.test 11 3 9 2475880078570760549798248449 4951760157141521099596496896 1 0 rule91_3=true := by decide +kernel

private def rule91_11 : Tree := (.force 3 (.force 43 (.force 2731 (.force 683 (.clash 3)))))
private theorem rule91_11_ok : checkWith HighOddComponentPrimes.test 5 11 121 2475880078570760549798248449 4951760157141521099596496896 1 0 rule91_11=true := by decide +kernel

private def rule91_43 : Tree := (.force 3 (.force 2731 (.force 683 (.clash 3))))
private theorem rule91_43_ok : checkWith HighOddComponentPrimes.test 4 43 1849 2475880078570760549798248449 4951760157141521099596496896 1 0 rule91_43=true := by decide +kernel

theorem bound91 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2475880078570760549798248449 4951760157141521099596496896 1 S) : 2^91*r^b≤200000000 := by
  have cases := restrict91 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule91_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule91_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule91_43_ok).elim

private theorem restrict92 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4951760157141521099596496897 9903520314283042199192993792 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2621520083192569993904027769) (V:=4951760157141521099596496896) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=873840027730856664634675923) (V:=1237940039285380274899124224) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule92_3 : Tree := (.force 17 (.force 291280009243618888211558641 (.force 11 (.force 97591777 (.force 48795889 (.force 5 (.clash 11)))))))
private theorem rule92_3_ok : checkWith HighOddComponentPrimes.test 7 3 9 4951760157141521099596496897 9903520314283042199192993792 1 0 rule92_3=true := by decide +kernel

private def rule92_17 : Tree := (.force 291280009243618888211558641 (.force 11 (.force 3 (.force 97591777 (.force 48795889 (.force 5 (.clash 3)))))))
private theorem rule92_17_ok : checkWith HighOddComponentPrimes.test 7 17 289 4951760157141521099596496897 9903520314283042199192993792 1 0 rule92_17=true := by decide +kernel

theorem bound92 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4951760157141521099596496897 9903520314283042199192993792 1 S) : 2^92*r^b≤200000000 := by
  have cases := restrict92 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule92_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule92_17_ok).elim

private theorem restrict93 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9903520314283042199192993793 19807040628566084398385987584 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3301173438094347399730997931) (V:=4951760157141521099596496896) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule93_3 : Tree := (.force 529510939 (.force 5 (.force 7 (.force 193 (.force 97 (.clash 7))))))
private theorem rule93_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 9903520314283042199192993793 19807040628566084398385987584 1 0 rule93_3=true := by decide +kernel

theorem bound93 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9903520314283042199192993793 19807040628566084398385987584 1 S) : 2^93*r^b≤200000000 := by
  have cases := restrict93 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule93_3_ok).elim

private theorem restrict94 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 19807040628566084398385987585 39614081257132168796771975168 1 S) : r∈([3,5,3761] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,3761] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11884224377139650639031592551) (V:=19807040628566084398385987584) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3961408125713216879677197517) (V:=4951760157141521099596496896) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3761 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1981230705787439763539699157) (V:=2475880078570760549798248448) (g:=7522) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule94_3 : Tree := (.force 5 (.force 3761 (.force 11 (.force 19 (.clash 5)))))
private theorem rule94_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 19807040628566084398385987585 39614081257132168796771975168 1 0 rule94_3=true := by decide +kernel

private def rule94_5 : Tree := (.force 3761 (.force 3 (.clash 3)))
private theorem rule94_5_ok : checkWith HighOddComponentPrimes.test 3 5 25 19807040628566084398385987585 39614081257132168796771975168 1 0 rule94_5=true := by decide +kernel

private def rule94_3761 : Tree := (.force 5 (.force 3 (.force 7484047069 (.clash 5))))
private theorem rule94_3761_ok : checkWith HighOddComponentPrimes.test 4 3761 14145121 19807040628566084398385987585 39614081257132168796771975168 1 0 rule94_3761=true := by decide +kernel

theorem bound94 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 19807040628566084398385987585 39614081257132168796771975168 1 S) : 2^94*r^b≤200000000 := by
  have cases := restrict94 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule94_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule94_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3761) big) rule94_3761_ok).elim

private theorem restrict95 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 39614081257132168796771975169 79228162514264337593543950336 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=13204693752377389598923991723) (V:=19807040628566084398385987584) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3601280114284742617888361379) (V:=4951760157141521099596496896) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule95_3 : Tree := (.force 11 (.force 2281 (.force 7 (.force 163 (.force 41 (.clash 7))))))
private theorem rule95_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 39614081257132168796771975169 79228162514264337593543950336 1 0 rule95_3=true := by decide +kernel

private def rule95_11 : Tree := (.force 3 (.force 2281 (.force 7 (.force 163 (.force 41 (.clash 3))))))
private theorem rule95_11_ok : checkWith HighOddComponentPrimes.test 6 11 121 39614081257132168796771975169 79228162514264337593543950336 1 0 rule95_11=true := by decide +kernel

theorem bound95 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 39614081257132168796771975169 79228162514264337593543950336 1 S) : 2^95*r^b≤200000000 := by
  have cases := restrict95 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule95_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule95_11_ok).elim

private theorem restrict96 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 79228162514264337593543950337 158456325028528675187087900672 1 S) : r∈([3,107,641] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,107,641] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 641 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=39675881695910846127188156097) (V:=79228162514264337593543950336) (g:=1282) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13225293898636948709062718699) (V:=19807040628566084398385987584) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 107 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3337223694048575842473770139) (V:=4951760157141521099596496896) (g:=428) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule96_3 : Tree := (.force 641 (.force 107 (.force 6700417 (.force 3350209 (.force 5 (.force 335021 (.force 55837 (.force 27919 (.clash 5)))))))))
private theorem rule96_3_ok : checkWith HighOddComponentPrimes.test 9 3 9 79228162514264337593543950337 158456325028528675187087900672 1 0 rule96_3=true := by decide +kernel

private def rule96_107 : Tree := (.force 641 (.force 3 (.force 6700417 (.force 3350209 (.force 5 (.clash 3))))))
private theorem rule96_107_ok : checkWith HighOddComponentPrimes.test 6 107 11449 79228162514264337593543950337 158456325028528675187087900672 1 0 rule96_107=true := by decide +kernel

private def rule96_641 : Tree := (.force 6700417 (.force 3350209 (.force 5 (.force 3 (.force 335021 (.clash 3))))))
private theorem rule96_641_ok : checkWith HighOddComponentPrimes.test 6 641 410881 79228162514264337593543950337 158456325028528675187087900672 1 0 rule96_641=true := by decide +kernel

theorem bound96 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 79228162514264337593543950337 158456325028528675187087900672 1 S) : 2^96*r^b≤200000000 := by
  have cases := restrict96 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule96_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 107) big) rule96_107_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 641) big) rule96_641_ok).elim

private theorem restrict97 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 158456325028528675187087900673 316912650057057350374175801344 1 S) : r∈([3,971] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,971] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=52818775009509558395695966891) (V:=79228162514264337593543950336) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 971 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=13218292819063669093876539603) (V:=19807040628566084398385987584) (g:=3884) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule97_3 : Tree := (.force 971 (.force 1553 (.force 7 (.force 37 (.force 19 (.force 5 (.force 31817 (.force 5303 (.force 13 (.clash 7))))))))))
private theorem rule97_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 158456325028528675187087900673 316912650057057350374175801344 1 0 rule97_3=true := by decide +kernel

private def rule97_971 : Tree := (.force 3 (.force 1553 (.clash 3)))
private theorem rule97_971_ok : checkWith HighOddComponentPrimes.test 3 971 942841 158456325028528675187087900673 316912650057057350374175801344 1 0 rule97_971=true := by decide +kernel

theorem bound97 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 158456325028528675187087900673 316912650057057350374175801344 1 S) : 2^97*r^b≤200000000 := by
  have cases := restrict97 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule97_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 971) big) rule97_971_ok).elim

private theorem restrict98 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 316912650057057350374175801345 633825300114114700748351602688 1 S) : r∈([3,5,29] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,29] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=190147590034234410224505480807) (V:=316912650057057350374175801344) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=63382530011411470074835160269) (V:=79228162514264337593543950336) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 29 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=32784067247281794866294048415) (V:=39614081257132168796771975168) (g:=58) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule98_3 : Tree := (.force 5 (.force 29 (.clash 5)))
private theorem rule98_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 316912650057057350374175801345 633825300114114700748351602688 1 0 rule98_3=true := by decide +kernel

private def rule98_5 : Tree := (.force 29 (.force 3 (.force 113 (.clash 3))))
private theorem rule98_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 316912650057057350374175801345 633825300114114700748351602688 1 0 rule98_5=true := by decide +kernel

private def rule98_29 : Tree := (.force 5 (.force 3 (.force 113 (.clash 3))))
private theorem rule98_29_ok : checkWith HighOddComponentPrimes.test 4 29 841 316912650057057350374175801345 633825300114114700748351602688 1 0 rule98_29=true := by decide +kernel

theorem bound98 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 316912650057057350374175801345 633825300114114700748351602688 1 S) : 2^98*r^b≤200000000 := by
  have cases := restrict98 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule98_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule98_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 29) big) rule98_29_ok).elim

private theorem restrict99 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 633825300114114700748351602689 1267650600228229401496703205376 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=211275100038038233582783867563) (V:=316912650057057350374175801344) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule99_3 : Tree := (.force 19 (.force 5 (.force 67 (.force 17 (.force 683 (.clash 19))))))
private theorem rule99_3_ok : checkWith HighOddComponentPrimes.test 6 3 9 633825300114114700748351602689 1267650600228229401496703205376 1 0 rule99_3=true := by decide +kernel

theorem bound99 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 633825300114114700748351602689 1267650600228229401496703205376 1 S) : 2^99*r^b≤200000000 := by
  have cases := restrict99 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule99_3_ok).elim

private theorem restrict100 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1267650600228229401496703205377 2535301200456458802993406410752 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=671109141297297918439431108729) (V:=1267650600228229401496703205376) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=223703047099099306146477036243) (V:=316912650057057350374175801344) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule100_3 : Tree := (.force 17 (.force 401 (.force 67 (.clash 17))))
private theorem rule100_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 1267650600228229401496703205377 2535301200456458802993406410752 1 0 rule100_3=true := by decide +kernel

private def rule100_17 : Tree := (.force 401 (.force 3 (.force 67 (.force 61681 (.force 30841 (.force 7 (.force 2203 (.force 19 (.force 5 (.clash 3))))))))))
private theorem rule100_17_ok : checkWith HighOddComponentPrimes.test 10 17 289 1267650600228229401496703205377 2535301200456458802993406410752 1 0 rule100_17=true := by decide +kernel

theorem bound100 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1267650600228229401496703205377 2535301200456458802993406410752 1 S) : 2^100*r^b≤200000000 := by
  have cases := restrict100 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule100_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule100_17_ok).elim

end OddComponent91To100

#print axioms OddComponent91To100.bound91
#print axioms OddComponent91To100.bound92
#print axioms OddComponent91To100.bound93
#print axioms OddComponent91To100.bound94
#print axioms OddComponent91To100.bound95
#print axioms OddComponent91To100.bound96
#print axioms OddComponent91To100.bound97
#print axioms OddComponent91To100.bound98
#print axioms OddComponent91To100.bound99
#print axioms OddComponent91To100.bound100
