import PrimePowerDecision

/-! Decision trees and coverage for binary exponents 33 to 40. -/
namespace OddComponent33To40
open PrimePowerBalance PrimePowerDecision
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private theorem restrict33 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 8589934593 17179869184 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=2863311531) (V:=4294967296) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule33_3 : Tree := (.force 67 (.force 17 (.force 683 (.force 19 (.force 5 (.force 20857 (.force 10429 (.clash 5))))))))
private theorem rule33_3_ok : check 8 3 9 8589934593 17179869184 1 0 rule33_3=true := by decide +kernel

theorem bound33 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 8589934593 17179869184 1 S) : 2^33*r^b≤200000000 := by
  have cases := restrict33 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule33_3_ok).elim

private theorem restrict34 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 17179869185 34359738368 1 S) : r∈([3,5,137] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,137] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=10307921511) (V:=17179869184) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3435973837) (V:=4294967296) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 137 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=1730526969) (V:=2147483648) (g:=274) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule34_3 : Tree := (.force 5 (.force 137 (.force 23 (.force 953 (.force 53 (.force 26317 (.force 13159 (.clash 5))))))))
private theorem rule34_3_ok : check 8 3 9 17179869185 34359738368 1 0 rule34_3=true := by decide +kernel

private def rule34_5 : Tree := (.force 137 (.force 3 (.force 23 (.clash 3))))
private theorem rule34_5_ok : check 4 5 25 17179869185 34359738368 1 0 rule34_5=true := by decide +kernel

private def rule34_137 : Tree := (.force 5 (.force 3 (.force 953 (.clash 3))))
private theorem rule34_137_ok : check 4 137 18769 17179869185 34359738368 1 0 rule34_137=true := by decide +kernel

theorem bound34 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 17179869185 34359738368 1 S) : 2^34*r^b≤200000000 := by
  have cases := restrict34 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule34_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule34_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 137) big) rule34_137_ok).elim

private theorem restrict35 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 34359738369 68719476736 1 S) : r∈([3,11] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=11453246123) (V:=17179869184) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=3123612579) (V:=4294967296) (g:=44) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule35_3 : Tree := (.force 11 (.force 43 (.clash 11)))
private theorem rule35_3_ok : check 3 3 9 34359738369 68719476736 1 0 rule35_3=true := by decide +kernel

private def rule35_11 : Tree := (.force 3 (.force 43 (.force 281 (.clash 3))))
private theorem rule35_11_ok : check 4 11 121 34359738369 68719476736 1 0 rule35_11=true := by decide +kernel

theorem bound35 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 34359738369 68719476736 1 S) : 2^35*r^b≤200000000 := by
  have cases := restrict35 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule35_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule35_11_ok).elim

private theorem restrict36 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 68719476737 137438953472 1 S) : r∈([3,17] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,17] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 17 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=36380899449) (V:=68719476736) (g:=34) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=12126966483) (V:=17179869184) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  exact st1.fresh _ mem2 (by decide +kernel)

private def rule36_3 : Tree := (.force 17 (.force 241 (.force 11 (.clash 11))))
private theorem rule36_3_ok : check 4 3 9 68719476737 137438953472 1 0 rule36_3=true := by decide +kernel

private def rule36_17 : Tree := (.force 241 (.force 11 (.force 3 (.clash 11))))
private theorem rule36_17_ok : check 4 17 289 68719476737 137438953472 1 0 rule36_17=true := by decide +kernel

theorem bound36 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 68719476737 137438953472 1 S) : 2^36*r^b≤200000000 := by
  have cases := restrict36 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule36_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 17) big) rule36_17_ok).elim

private theorem restrict37 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 137438953473 274877906944 1 S) : r∈([3,7,127,1777,25781083] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,7,127,1777,25781083] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=45812984491) (V:=68719476736) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 1777 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=22919382787) (V:=34359738368) (g:=3554) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=3274197541) (V:=4294967296) (g:=56) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 127 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=25781083) (V:=33554432) (g:=16256) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 25781083 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  have st4 := st3.take (U:=6445271) (V:=8388608) (g:=103124332) mem4 (by decide) (by decide +kernel) (by decide +kernel)
  have hp5 : Nat.Prime 7 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem5 := st4.demand hp5 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp5)
  exact st4.fresh _ mem5 (by decide +kernel)

private def rule37_3 : Tree := (.force 1777 (.force 7 (.force 127 (.force 25781083 (.clash 7)))))
private theorem rule37_3_ok : check 5 3 9 137438953473 274877906944 1 0 rule37_3=true := by decide +kernel

private def rule37_7 : Tree := (.force 3 (.force 1777 (.force 127 (.force 25781083 (.force 920753 (.clash 3))))))
private theorem rule37_7_ok : check 6 7 49 137438953473 274877906944 1 0 rule37_7=true := by decide +kernel

private def rule37_127 : Tree := (.force 3 (.force 1777 (.force 7 (.force 25781083 (.clash 7)))))
private theorem rule37_127_ok : check 5 127 16129 137438953473 274877906944 1 0 rule37_127=true := by decide +kernel

private def rule37_1777 : Tree := (.force 3 (.force 25781083 (.force 7 (.force 920753 (.clash 3)))))
private theorem rule37_1777_ok : check 5 1777 3157729 137438953473 274877906944 1 0 rule37_1777=true := by decide +kernel

private def branch0 : Tree := .branch 18 84 [
  (67,(.clash 17)),(71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),
  (83,(.clash 3))]

private def branch1 : Tree := .branch 19 82 [
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,branch0),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5))]

private def branch2 : Tree := .branch 24 91 [
  (5,(.clash 3)),(11,(.clash 3)),(13,(.clash 7)),(17,(.clash 3)),
  (19,(.clash 5)),(23,(.clash 3)),(29,(.clash 3)),(31,branch1),
  (37,(.clash 19)),(41,(.clash 3)),(43,(.clash 11)),(47,(.clash 3)),
  (53,(.clash 3)),(59,(.clash 3)),(61,(.clash 31)),(67,(.clash 17)),
  (71,(.clash 3)),(73,(.clash 37)),(79,(.clash 5)),(83,(.clash 3)),
  (89,(.clash 3))]

private def rule37_25781083 : Tree := (.force 3 (.force 1777 (.force 7 (.force 127 branch2))))
private theorem rule37_25781083_ok : check 8 25781083 664664240652889 137438953473 274877906944 1 0 rule37_25781083=true := by decide +kernel

theorem bound37 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 137438953473 274877906944 1 S) : 2^37*r^b≤200000000 := by
  have cases := restrict37 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule37_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 7) big) rule37_7_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 127) big) rule37_127_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 1777) big) rule37_1777_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 25781083) big) rule37_25781083_ok).elim

private theorem restrict38 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 274877906945 549755813888 1 S) : r∈([3,5,229] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,5,229] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=164926744167) (V:=274877906944) (g:=10) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=54975581389) (V:=68719476736) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 229 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=27607824715) (V:=34359738368) (g:=458) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 5 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  exact st2.fresh _ mem3 (by decide +kernel)

private def rule38_3 : Tree := (.force 5 (.force 229 (.clash 5)))
private theorem rule38_3_ok : check 3 3 9 274877906945 549755813888 1 0 rule38_3=true := by decide +kernel

private def rule38_5 : Tree := (.force 229 (.force 23 (.force 3 (.force 457 (.clash 229)))))
private theorem rule38_5_ok : check 5 5 25 274877906945 549755813888 1 0 rule38_5=true := by decide +kernel

private def rule38_229 : Tree := (.force 5 (.force 3 (.force 457 (.force 525313 (.force 262657 (.force 11 (.clash 3)))))))
private theorem rule38_229_ok : check 7 229 52441 274877906945 549755813888 1 0 rule38_229=true := by decide +kernel

theorem bound38 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 274877906945 549755813888 1 S) : 2^38*r^b≤200000000 := by
  have cases := restrict38 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule38_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 5) big) rule38_5_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 229) big) rule38_229_ok).elim

private theorem restrict39 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 549755813889 1099511627776 1 S) : r∈([3] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=183251937963) (V:=274877906944) (g:=12) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  exact st0.fresh _ mem1 (by decide +kernel)

private def rule39_3 : Tree := (.force 2731 (.force 683 (.force 19 (.force 5 (.force 22366891 (.force 557 (.force 31 (.force 10039 (.clash 5)))))))))
private theorem rule39_3_ok : check 9 3 9 549755813889 1099511627776 1 0 rule39_3=true := by decide +kernel

theorem bound39 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 549755813889 1099511627776 1 S) : 2^39*r^b≤200000000 := by
  have cases := restrict39 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule39_3_ok).elim

private theorem restrict40 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (st : State r b 1099511627777 2199023255552 1 S) : r∈([3,11,43,257] : List ℕ) := by
  by_contra outside
  have avoid {p : ℕ} (mem : p∈([3,11,43,257] : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=
    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)
  have hp0 : Nat.Prime 257 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem0 := st.demand hp0 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp0)
  have st0 := st.take (U:=551894941569) (V:=1099511627776) (g:=514) mem0 (by decide) (by decide +kernel) (by decide +kernel)
  have hp1 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem1 := st0.demand hp1 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp1)
  have st1 := st0.take (U:=183964980523) (V:=274877906944) (g:=12) mem1 (by decide) (by decide +kernel) (by decide +kernel)
  have hp2 : Nat.Prime 43 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem2 := st1.demand hp2 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp2)
  have st2 := st1.take (U:=47060808971) (V:=68719476736) (g:=172) mem2 (by decide) (by decide +kernel) (by decide +kernel)
  have hp3 : Nat.Prime 11 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem3 := st2.demand hp3 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp3)
  have st3 := st2.take (U:=12834766083) (V:=17179869184) (g:=44) mem3 (by decide) (by decide +kernel) (by decide +kernel)
  have hp4 : Nat.Prime 3 := CoreRows.checkPrime_sound (by decide +kernel)
  have mem4 := st3.demand hp4 (by decide +kernel) (by decide +kernel) (avoid (by decide) hp4)
  exact st3.fresh _ mem4 (by decide +kernel)

private def rule40_3 : Tree := (.force 257 (.force 43 (.force 11 (.force 4278255361 (.force 2139127681 (.force 101 (.force 17 (.force 10589741 (.clash 17)))))))))
private theorem rule40_3_ok : check 9 3 9 1099511627777 2199023255552 1 0 rule40_3=true := by decide +kernel

private def rule40_11 : Tree := (.force 257 (.force 3 (.force 43 (.force 4278255361 (.force 2139127681 (.force 101 (.clash 3)))))))
private theorem rule40_11_ok : check 7 11 121 1099511627777 2199023255552 1 0 rule40_11=true := by decide +kernel

private def rule40_43 : Tree := (.force 257 (.force 3 (.force 4278255361 (.force 2139127681 (.force 101 (.clash 3))))))
private theorem rule40_43_ok : check 6 43 1849 1099511627777 2199023255552 1 0 rule40_43=true := by decide +kernel

private def rule40_257 : Tree := (.force 4278255361 (.force 2139127681 (.force 101 (.force 3 (.force 17 (.clash 3))))))
private theorem rule40_257_ok : check 6 257 66049 1099511627777 2199023255552 1 0 rule40_257=true := by decide +kernel

theorem bound40 {r b : ℕ} {S : Finset ℕ} (pr : Nat.Prime r) (big : 2≤b) (st : State r b 1099511627777 2199023255552 1 S) : 2^40*r^b≤200000000 := by
  have cases := restrict40 pr st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 3) big) rule40_3_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 11) big) rule40_11_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 43) big) rule40_43_ok).elim
  · exact (sound st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < 257) big) rule40_257_ok).elim

end OddComponent33To40

#print axioms OddComponent33To40.bound33
#print axioms OddComponent33To40.bound34
#print axioms OddComponent33To40.bound35
#print axioms OddComponent33To40.bound36
#print axioms OddComponent33To40.bound37
#print axioms OddComponent33To40.bound38
#print axioms OddComponent33To40.bound39
#print axioms OddComponent33To40.bound40
