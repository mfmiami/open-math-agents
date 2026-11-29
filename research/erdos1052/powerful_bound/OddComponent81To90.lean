import HighOddComponentPrimes
import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 81 to 90. -/
namespace OddComponent81To90
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict81 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 2417851639229258349412353 4835703278458516698824704 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=805950546409752783137451) (V:=1208925819614629174706176) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule81_3 : Tree := (.force 19 (.force 5 (.force 163 (.force 41 (.force 7 (.force 135433 (.force 13 (.clash 7))))))))
private theorem rule81_3_ok : checkWith HighOddComponentPrimes.test 8 3 9 2417851639229258349412353 4835703278458516698824704 1 0 rule81_3=true := by decide +kernel

theorem bound81 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 2417851639229258349412353 4835703278458516698824704 1 S) : 2^81*r^b≤200000000 := by
  have cases := restrict81 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule81_3_ok).elim

private theorem restrict82 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 4835703278458516698824705 9671406556917033397649408 1 S) : r∈([3,5,10169] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,10169] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2901421967075110019294823) (V:=4835703278458516698824704) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=967140655691703339764941) (V:=1208925819614629174706176) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 10169 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=483617881226503243456065) (V:=604462909807314587353088) (g:=20338) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule82_3 : Tree := (.force 5 (.force 10169 (.clash 5)))
private theorem rule82_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 4835703278458516698824705 9671406556917033397649408 1 0 rule82_3=true := by decide +kernel

private def rule82_5 : Tree := (.force 10169 (.force 3 (.clash 3)))
private theorem rule82_5_ok : checkWith HighOddComponentPrimes.test 3 5 25 4835703278458516698824705 9671406556917033397649408 1 0 rule82_5=true := by decide +kernel

private def rule82_10169 : Tree := (.force 5 (.force 3 (.force 181549 (.clash 5))))
private theorem rule82_10169_ok : checkWith HighOddComponentPrimes.test 4 10169 103408561 4835703278458516698824705 9671406556917033397649408 1 0 rule82_10169=true := by decide +kernel

theorem bound82 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 4835703278458516698824705 9671406556917033397649408 1 S) : 2^82*r^b≤200000000 := by
  have cases := restrict82 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule82_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule82_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 10169) big) rule82_10169_ok).elim

private theorem restrict83 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 9671406556917033397649409 19342813113834066795298816 1 S) : r∈([3,5,499] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,499] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=3223802185639011132549803) (V:=4835703278458516698824704) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 499 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=807565677765283349837125) (V:=1208925819614629174706176) (g:=1996) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=484539406659170009902275) (V:=604462909807314587353088) (g:=10) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule83_3 : Tree := (.force 499 (.force 5 (.clash 5)))
private theorem rule83_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 9671406556917033397649409 19342813113834066795298816 1 0 rule83_3=true := by decide +kernel

private def rule83_5 : Tree := (.force 3 (.force 499 (.force 1163 (.clash 3))))
private theorem rule83_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 9671406556917033397649409 19342813113834066795298816 1 0 rule83_5=true := by decide +kernel

private def rule83_499 : Tree := (.force 3 (.force 1163 (.clash 3)))
private theorem rule83_499_ok : checkWith HighOddComponentPrimes.test 3 499 249001 9671406556917033397649409 19342813113834066795298816 1 0 rule83_499=true := by decide +kernel

theorem bound83 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 9671406556917033397649409 19342813113834066795298816 1 S) : 2^83*r^b≤200000000 := by
  have cases := restrict83 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule83_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule83_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 499) big) rule83_499_ok).elim

private theorem restrict84 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 19342813113834066795298817 38685626227668133590597632 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=10240312824970976538687609) (V:=19342813113834066795298816) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3413437608323658846229203) (V:=4835703278458516698824704) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule84_3 : Tree := (.force 17 (.force 241 (.force 11 (.clash 11))))
private theorem rule84_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 19342813113834066795298817 38685626227668133590597632 1 0 rule84_3=true := by decide +kernel

private def rule84_17 : Tree := (.force 241 (.force 11 (.force 3 (.clash 11))))
private theorem rule84_17_ok : checkWith HighOddComponentPrimes.test 4 17 289 19342813113834066795298817 38685626227668133590597632 1 0 rule84_17=true := by decide +kernel

theorem bound84 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 19342813113834066795298817 38685626227668133590597632 1 S) : 2^84*r^b≤200000000 := by
  have cases := restrict84 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule84_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule84_17_ok).elim

private theorem restrict85 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 38685626227668133590597633 77371252455336267181195264 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=12895208742556044530199211) (V:=19342813113834066795298816) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3516875111606193962781603) (V:=4835703278458516698824704) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule85_3 : Tree := (.force 11 (.force 43691 (.clash 11)))
private theorem rule85_3_ok : checkWith HighOddComponentPrimes.test 3 3 9 38685626227668133590597633 77371252455336267181195264 1 0 rule85_3=true := by decide +kernel

private def rule85_11 : Tree := (.force 3 (.force 43691 (.clash 3)))
private theorem rule85_11_ok : checkWith HighOddComponentPrimes.test 3 11 121 38685626227668133590597633 77371252455336267181195264 1 0 rule85_11=true := by decide +kernel

theorem bound85 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 38685626227668133590597633 77371252455336267181195264 1 S) : 2^85*r^b≤200000000 := by
  have cases := restrict85 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule85_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule85_11_ok).elim

private theorem restrict86 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 77371252455336267181195265 154742504910672534362390528 1 S) : r∈([3,5,173] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,173] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=46422751473201760308717159) (V:=77371252455336267181195264) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=15474250491067253436239053) (V:=19342813113834066795298816) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 173 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=7781848512848849993946807) (V:=9671406556917033397649408) (g:=346) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule86_3 : Tree := (.force 5 (.force 173 (.force 29 (.clash 5))))
private theorem rule86_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 77371252455336267181195265 154742504910672534362390528 1 0 rule86_3=true := by decide +kernel

private def rule86_5 : Tree := (.force 173 (.force 3 (.force 29 (.clash 3))))
private theorem rule86_5_ok : checkWith HighOddComponentPrimes.test 4 5 25 77371252455336267181195265 154742504910672534362390528 1 0 rule86_5=true := by decide +kernel

private def rule86_173 : Tree := (.force 5 (.force 3 (.force 101653 (.force 7 (.force 53 (.clash 3))))))
private theorem rule86_173_ok : checkWith HighOddComponentPrimes.test 6 173 29929 77371252455336267181195265 154742504910672534362390528 1 0 rule86_173=true := by decide +kernel

theorem bound86 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 77371252455336267181195265 154742504910672534362390528 1 S) : 2^86*r^b≤200000000 := by
  have cases := restrict86 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule86_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule86_5_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 173) big) rule86_173_ok).elim

private theorem restrict87 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 154742504910672534362390529 309485009821345068724781056 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=51580834970224178120796843) (V:=77371252455336267181195264) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule87_3 : Tree := (.force 59 (.force 5 (.force 3033169 (.clash 5))))
private theorem rule87_3_ok : checkWith HighOddComponentPrimes.test 4 3 9 154742504910672534362390529 309485009821345068724781056 1 0 rule87_3=true := by decide +kernel

theorem bound87 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 154742504910672534362390529 309485009821345068724781056 1 S) : 2^87*r^b≤200000000 := by
  have cases := restrict87 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule87_3_ok).elim

private theorem restrict88 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 309485009821345068724781057 618970019642690137449562112 1 S) : r∈([3,11,43,257] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,257] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 257 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=155344615824721843834617729) (V:=309485009821345068724781056) (g:=514) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=51781538608240614611539243) (V:=77371252455336267181195264) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=13246440109084808388998411) (V:=19342813113834066795298816) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=3612665484295856833363203) (V:=4835703278458516698824704) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule88_3 : Tree := (.force 257 (.force 43 (.force 11 (.force 229153 (.force 114577 (.force 59 (.force 5 (.force 971 (.force 119782433 (.clash 43))))))))))
private theorem rule88_3_ok : checkWith HighOddComponentPrimes.test 10 3 9 309485009821345068724781057 618970019642690137449562112 1 0 rule88_3=true := by decide +kernel

private def rule88_11 : Tree := (.force 257 (.force 3 (.force 43 (.force 229153 (.force 114577 (.force 59 (.clash 3)))))))
private theorem rule88_11_ok : checkWith HighOddComponentPrimes.test 7 11 121 309485009821345068724781057 618970019642690137449562112 1 0 rule88_11=true := by decide +kernel

private def rule88_43 : Tree := (.force 257 (.force 3 (.force 229153 (.force 114577 (.force 59 (.clash 3))))))
private theorem rule88_43_ok : checkWith HighOddComponentPrimes.test 6 43 1849 309485009821345068724781057 618970019642690137449562112 1 0 rule88_43=true := by decide +kernel

private def rule88_257 : Tree := (.force 229153 (.force 114577 (.force 59 (.force 3 (.force 5 (.clash 3))))))
private theorem rule88_257_ok : checkWith HighOddComponentPrimes.test 6 257 66049 309485009821345068724781057 618970019642690137449562112 1 0 rule88_257=true := by decide +kernel

theorem bound88 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 309485009821345068724781057 618970019642690137449562112 1 S) : 2^88*r^b≤200000000 := by
  have cases := restrict88 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule88_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule88_11_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule88_43_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 257) big) rule88_257_ok).elim

private theorem restrict89 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 618970019642690137449562113 1237940039285380274899124224 1 S) : r∈([3,179] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,179] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=206323339880896712483187371) (V:=309485009821345068724781056) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 179 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=51868996059443307607505205) (V:=77371252455336267181195264) (g:=716) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule89_3 : Tree := (.force 179 (.force 5 (.force 62020897 (.force 2459 (.clash 5)))))
private theorem rule89_3_ok : checkWith HighOddComponentPrimes.test 5 3 9 618970019642690137449562113 1237940039285380274899124224 1 0 rule89_3=true := by decide +kernel

private def rule89_179 : Tree := (.force 3 (.force 62020897 (.force 2459 (.clash 3))))
private theorem rule89_179_ok : checkWith HighOddComponentPrimes.test 4 179 32041 618970019642690137449562113 1237940039285380274899124224 1 0 rule89_179=true := by decide +kernel

theorem bound89 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 618970019642690137449562113 1237940039285380274899124224 1 S) : 2^89*r^b≤200000000 := by
  have cases := restrict89 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule89_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 179) big) rule89_179_ok).elim

private theorem restrict90 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1237940039285380274899124225 2475880078570760549798248448 1 S) : r∈([3,5] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=742764023571228164939474535) (V:=1237940039285380274899124224) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=247588007857076054979824845) (V:=309485009821345068724781056) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule90_3 : Tree := (.force 5 (.clash 5))
private theorem rule90_3_ok : checkWith HighOddComponentPrimes.test 2 3 9 1237940039285380274899124225 2475880078570760549798248448 1 0 rule90_3=true := by decide +kernel

private def rule90_5 : Tree := (.force 13 (.force 7 (.force 37 (.force 19 (.force 41 (.force 3 (.clash 7)))))))
private theorem rule90_5_ok : checkWith HighOddComponentPrimes.test 7 5 25 1237940039285380274899124225 2475880078570760549798248448 1 0 rule90_5=true := by decide +kernel

theorem bound90 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1237940039285380274899124225 2475880078570760549798248448 1 S) : 2^90*r^b≤200000000 := by
  have cases := restrict90 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule90_3_ok).elim
  · exact (soundWith HighOddComponentPrimes.valid st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule90_5_ok).elim

end OddComponent81To90

#print axioms OddComponent81To90.bound81
#print axioms OddComponent81To90.bound82
#print axioms OddComponent81To90.bound83
#print axioms OddComponent81To90.bound84
#print axioms OddComponent81To90.bound85
#print axioms OddComponent81To90.bound86
#print axioms OddComponent81To90.bound87
#print axioms OddComponent81To90.bound88
#print axioms OddComponent81To90.bound89
#print axioms OddComponent81To90.bound90
