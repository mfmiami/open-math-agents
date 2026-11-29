import StripBalance

/-! Finite arithmetic exclusions valid for every five-power at least 3,125. -/
namespace StripCertificates
open StripBalance
set_option maxRecDepth 8192


private theorem node0 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1 2 1 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=0) (m:=3) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [] (by decide +kernel)
  exact List.not_mem_nil cases

private theorem node1 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1 1 3 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node2 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3 4 1 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node1 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node3 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5 6 3 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=0) (m:=3) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [] (by decide +kernel)
  exact List.not_mem_nil cases

private theorem node4 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5 8 1 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=2) (m:=4) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [3] (by decide +kernel)
  obtain rfl := List.mem_singleton.mp cases
  exact node3 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node5 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5 6 273 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=0) (m:=3) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [] (by decide +kernel)
  exact List.not_mem_nil cases

private theorem node6 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5 8 91 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=2) (m:=4) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [3] (by decide +kernel)
  obtain rfl := List.mem_singleton.mp cases
  exact node5 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node7 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 35 64 13 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node6 yb (st.take mem (g:=56) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node8 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 65 128 1 S) : False := by
  have mem := st.demand (p:=13) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node7 yb (st.take mem (g:=26) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node9 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 75 88 9471 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node10 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 175 208 11193 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node11 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 25 32 861 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=4) (m:=16) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [11,13] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · exact node9 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node10 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node12 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 175 256 123 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node11 yb (st.take mem (g:=56) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node13 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 525 1024 41 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node12 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node14 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1025 2048 1 S) : False := by
  have mem := st.demand (p:=41) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node13 yb (st.take mem (g:=82) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node15 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1125 1088 3911884977 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node16 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 375 368 5292550263 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node17 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 1856 6673215549 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node18 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 125 124 7133437311 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node19 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2625 2624 9434546121 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node20 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1375 1376 9894767883 S) : False := by
  have mem := st.demand (p:=11) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node21 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 375 376 10815211407 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node22 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 3375 3392 12195876693 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node23 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 1888 13576541979 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node24 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 125 122 435139675971 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node25 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3875 3904 14036763741 S) : False := by
  have mem := st.demand (p:=31) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node24 yb (st.take mem (g:=992) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node26 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1125 1072 262096293459 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node27 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 2125 2144 15417429027 S) : False := by
  have mem := st.demand (p:=17) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node26 yb (st.take mem (g:=34) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node28 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1125 1136 16337872551 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node29 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4625 4672 16798094313 S) : False := by
  have mem := st.demand (p:=37) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node30 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5372 309038913183 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node31 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 1817 418111470777 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node32 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9164 527184028371 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node33 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2500 2449 563541547569 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node34 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 12956 745329143559 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node35 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6875 6794 781686662757 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node36 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 3750 3713 854401701153 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node37 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 16875 16748 963474258747 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node38 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9322 1072546816341 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node39 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 19375 19276 1108904335539 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node40 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 10625 10586 1217976893133 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node41 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5609 1290691931529 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node42 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 23125 23068 1327049450727 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node43 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 13114 1508837046717 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node44 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 28124 1617909604311 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node45 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 30625 30652 1763339681103 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node46 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 31875 31916 1836054719499 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node47 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 8125 8137 1872412238697 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node48 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 16875 16906 1945127277093 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node49 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 35625 35708 2054199834687 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node50 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 10000 10033 2308702469073 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node51 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 20625 20698 2381417507469 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node52 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 43125 43292 2490490065063 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node53 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 21875 21962 2526847584261 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node54 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 46875 47084 2708635180251 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node55 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 11875 11929 2744992699449 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node56 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5338 48519109369731 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node57 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 3750 3611 65643500911989 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node58 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9106 82767892454247 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node59 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5000 4867 88476022968333 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node60 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 12874 117016675538763 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node61 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6875 6751 122724806052849 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node62 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 7500 7379 134141067081021 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node63 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 16875 16642 151265458623279 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node64 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9263 168389850165537 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node65 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 19375 19154 174097980679623 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node66 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 10625 10519 191222372221881 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node67 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 11250 11147 202638633250053 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node68 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 23125 22922 208346763764139 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node69 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 13031 236887416334569 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node70 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 27946 254011807876827 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node71 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 30625 30458 276844329933171 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node72 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 31875 31714 288260590961343 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node73 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 16250 16171 293968721475429 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node74 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 16875 16799 305384982503601 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node75 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 35625 35482 322509374045859 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node76 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 20000 19939 362466287644461 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node77 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 20625 20567 373882548672633 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node78 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 43125 43018 391006940214891 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node79 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 21875 21823 396715070728977 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node80 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 46875 46786 425255723299407 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node81 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 23750 23707 430963853813493 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node82 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 25625 25591 465212636898009 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node83 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 26250 26219 476628897926181 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node84 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 54375 54322 493753289468439 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node85 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 28103 510877681010697 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node86 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 56875 56834 516585811524783 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node87 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 30000 29987 545126464095213 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node88 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 60625 60602 550834594609299 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node89 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 61875 61858 562250855637471 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node90 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 31250 31243 567958986151557 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node91 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 33125 33127 602207769236073 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node92 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 35000 35011 636456552320589 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node93 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 628 2854065257043 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=1) (m:=224) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [17,23,29,31,41,43,47,53,59,61,67,71,73,83,89,97,101,103,107,113,127,131,137,139,149,151,163,167,173,179,181,191,193,197,199,211,223] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node56 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node57 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node58 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node59 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node60 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node61 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node62 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node63 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node64 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node65 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node66 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node67 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node68 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node69 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node70 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node71 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node72 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node73 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node74 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node75 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node76 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node77 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node78 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node79 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node80 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node81 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node82 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node83 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node84 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node85 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node86 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node87 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node88 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node89 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node90 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node91 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node92 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node94 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 12877 121488650400117 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node95 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 25625 25754 2963137814637 S) : False := by
  have mem := st.demand (p:=41) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node94 yb (st.take mem (g:=82) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node96 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 13193 3035852853033 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node97 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 54375 54668 3144925410627 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node98 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 28282 3253997968221 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node99 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 56875 57196 3290355487419 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node100 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 632 18178759599 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=2) (m:=185) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [17,23,29,31,41,43,47,53,59,61,67,71,73,83,89,97,101,103,107,113,127,131,137,139,149,151,157,163,167,173,179,181] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node30 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node31 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node32 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node33 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node34 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node35 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node36 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node37 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node38 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node39 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node40 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node41 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node42 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node43 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node44 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node45 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node46 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node47 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node48 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node49 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node50 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node51 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node52 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node53 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node54 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node55 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node93 yb (st.take mem (g:=158) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node95 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node96 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node97 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node98 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node99 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node101 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2625 2656 19099203123 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node102 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5696 20479868409 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node103 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6125 6208 22320755457 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node104 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6375 6464 23241198981 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node105 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1625 1648 23701420743 S) : False := by
  have mem := st.demand (p:=13) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node106 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 3375 3424 24621864267 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node107 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 7125 7232 26002529553 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node108 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 125 127 29224081887 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node109 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4125 4192 30144525411 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node110 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 8625 8768 31525190697 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node111 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4375 4448 31985412459 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node112 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9536 34286521269 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node113 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2375 2416 34746743031 S) : False := by
  have mem := st.demand (p:=19) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node114 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 9875 10048 36127408317 S) : False := by
  have mem := st.demand (p:=79) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node93 yb (st.take mem (g:=1264) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node115 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2625 2608 1537831017723 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node116 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5125 5216 37508073603 S) : False := by
  have mem := st.demand (p:=41) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node115 yb (st.take mem (g:=82) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node117 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 2625 2672 38428517127 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node118 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 10875 11072 39809182413 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node119 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5728 41189847699 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node120 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 11375 11584 41650069461 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node121 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 375 382 43951178271 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node122 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6125 6176 4307905803201 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node123 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 12125 12352 44411400033 S) : False := by
  have mem := st.demand (p:=97) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node122 yb (st.take mem (g:=194) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node124 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 12375 12608 45331843557 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node125 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 27064 778465110423 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node126 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9154 1053217502337 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node127 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 46875 46168 1327969894251 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node128 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 6250 6169 1419554024889 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node129 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 65625 65272 1877474678079 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node130 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 34375 34228 1969058808717 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node131 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 9353 2152227069993 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node132 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 84375 84376 2426979461907 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node133 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 46875 46964 2701731853821 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node134 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 12500 12139 86592795518229 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node135 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 96875 97112 2793315984459 S) : False := by
  have mem := st.demand (p:=31) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node134 yb (st.take mem (g:=248) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node136 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 26666 52157162398341 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node137 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 53125 53332 3068068376373 S) : False := by
  have mem := st.demand (p:=17) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node136 yb (st.take mem (g:=34) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node138 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 28258 3251236637649 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node139 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 115625 116216 3342820768287 S) : False := by
  have mem := st.demand (p:=37) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node140 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 15625 15721 3617573160201 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node141 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 65625 66068 3800741421477 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node142 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 140625 141688 4075493813391 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node143 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 153125 154424 4441830335943 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node144 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 159375 160792 4624998597219 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node145 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 40625 40994 4716582727857 S) : False := by
  have mem := st.demand (p:=13) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node146 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 84375 85172 4899750989133 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node147 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 178125 179896 5174503381047 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node148 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 25000 25273 5815592295513 S) : False := by
  exact st.impossible_parity (by decide +kernel)

private theorem node149 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 103125 104276 5998760556789 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node150 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 215625 218104 6273512948703 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node151 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 109375 110644 6365097079341 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node152 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 234375 237208 6823017732531 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node153 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 59375 60098 6914601863169 S) : False := by
  have mem := st.demand (p:=19) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node154 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 246875 249944 7189354255083 S) : False := by
  have mem := st.demand (p:=79) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node90 yb (st.take mem (g:=632) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node155 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3125 3184 45792065319 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=3) (m:=163) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [17,23,29,31,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,113,127,131,137,139,149,151,157] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node125 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node126 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node127 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node128 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node129 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node130 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node131 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node132 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node133 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node135 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node137 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node138 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node139 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node140 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node141 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node142 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node143 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node144 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node145 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node146 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node147 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node148 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node149 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node150 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node151 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node152 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node153 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node154 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node156 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 3375 3376 2573329982223 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node157 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 6625 6752 48553395891 S) : False := by
  have mem := st.demand (p:=53) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node156 yb (st.take mem (g:=106) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node158 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 875 892 51314726463 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node159 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 7125 7264 52235169987 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node160 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 1832 1211994010227 S) : False := by
  exact st.high (by decide) (by decide +kernel)

private theorem node161 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 14375 14656 52695391749 S) : False := by
  have mem := st.demand (p:=23) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node160 yb (st.take mem (g:=184) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node162 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 14625 14912 53615835273 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node163 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 1912 54996500559 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node164 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 15125 15424 55456722321 S) : False := by
  have mem := st.demand (p:=11) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node165 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 7875 8032 57757831131 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node166 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 125 128 230110881 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=6) (m:=256) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [17,23,29,31,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node15 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node16 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node17 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node18 yb (st.take mem (g:=32) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node19 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node20 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node21 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node22 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node23 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node25 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node27 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node28 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node29 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node100 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node101 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node102 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node103 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node104 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node105 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node106 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node107 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node108 yb (st.take mem (g:=128) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node109 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node110 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node111 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node112 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node113 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node114 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node116 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node117 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node118 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node119 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node120 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node121 yb (st.take mem (g:=64) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node123 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node124 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node155 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node157 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node158 yb (st.take mem (g:=32) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node159 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node161 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node162 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node163 yb (st.take mem (g:=16) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node164 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node165 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node167 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 375 512 76703627 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node166 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node168 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1375 2048 6973057 S) : False := by
  have mem := st.demand (p:=11) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node167 yb (st.take mem (g:=44) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node169 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 2725 4096 63973 S) : False := by
  have mem := st.demand (p:=109) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node168 yb (st.take mem (g:=218) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node170 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 10355 16384 3367 S) : False := by
  have mem := st.demand (p:=19) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node169 yb (st.take mem (g:=76) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node171 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 20165 32768 91 S) : False := by
  have mem := st.demand (p:=37) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node170 yb (st.take mem (g:=74) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node172 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 141155 262144 13 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node171 yb (st.take mem (g:=56) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node173 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 262145 524288 1 S) : False := by
  have mem := st.demand (p:=13) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node172 yb (st.take mem (g:=26) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node174 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4375 4576 1438232044021773 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node175 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 5984 1880764980643857 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node176 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 2024 2544564385576983 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node177 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 10208 3208363790510109 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node178 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 682 3429630258821151 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=0) (m:=3) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [] (by decide +kernel)
  exact List.not_mem_nil cases

private theorem node179 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 11875 13024 4093429663754277 S) : False := by
  have mem := st.demand (p:=19) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node180 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 13125 14432 4535962600376361 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node181 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 704 110633234155521 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=5) (m:=42) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [13,17,23,29,31,37,41] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node174 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node175 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node176 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node177 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node178 yb (st.take mem (g:=32) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node179 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node180 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node182 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4375 4992 130748367638343 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node183 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 1875 2176 170978634603987 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node184 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4375 4784 3007212455681889 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node185 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 5625 6256 3932508595891701 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node186 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 736 231324035052453 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=4) (m:=25) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [11,13,17] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl
  · exact node176 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node184 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node185 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node187 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 21875 24128 3791702661511947 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node188 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 28125 31552 4958380403515623 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node189 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 9375 10672 6708397016521137 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node190 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3125 3596 9041752500528489 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=1) (m:=7) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [] (by decide +kernel)
  exact List.not_mem_nil cases

private theorem node191 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3125 3712 291669435500919 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=6) (m:=35) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [11,13,17,23,31] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact node177 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node187 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node188 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node189 yb (st.take mem (g:=8) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node190 yb (st.take mem (g:=32) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node192 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 744 311784568983741 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=2) (m:=12) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [11] (by decide +kernel)
  obtain rfl := List.mem_singleton.mp cases
  exact node178 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node193 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 768 10057566741411 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=7) (m:=34) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [11,13,17,23,29,31] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node181 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node182 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node183 yb (st.take mem (g:=6) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node186 yb (st.take mem (g:=24) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node191 yb (st.take mem (g:=6) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node192 yb (st.take mem (g:=32) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node194 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1875 2816 36877744718507 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node181 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node195 {b : ℕ} {S : Finset ℕ} (_yb : 3125≤5^b) (st : State b 4375 6656 43582789212781 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact st.fresh _ mem (by decide +kernel)

private theorem node196 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5625 8704 56992878201329 S) : False := by
  have mem := st.demand (p:=3) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node183 yb (st.take mem (g:=12) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node197 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 625 1024 3352522247137 S) : False := by
  obtain ⟨p,mem,lt⟩ := st.small_prime (k:=9) (m:=18) yb (by decide +kernel) (by decide +kernel)
  have cases := st.option mem lt [3,11,13,17] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl|rfl|rfl
  · exact node193 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node194 yb (st.take mem (g:=4) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node195 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))
  · exact node196 yb (st.take mem (g:=2) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node198 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 2375 4096 176448539323 S) : False := by
  have mem := st.demand (p:=19) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node197 yb (st.take mem (g:=76) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node199 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 18875 32768 1168533373 S) : False := by
  have mem := st.demand (p:=151) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node198 yb (st.take mem (g:=1208) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node200 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 132125 262144 166933339 S) : False := by
  have mem := st.demand (p:=7) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node199 yb (st.take mem (g:=56) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node201 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 264125 524288 79003 S) : False := by
  have mem := st.demand (p:=2113) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node200 yb (st.take mem (g:=4226) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node202 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 2102435 4194304 397 S) : False := by
  have mem := st.demand (p:=199) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node201 yb (st.take mem (g:=1592) (by decide) (by decide +kernel) (by decide +kernel))

private theorem node203 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 4194305 8388608 1 S) : False := by
  have mem := st.demand (p:=397) (CoreRows.checkPrime_sound (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide)
  exact node202 yb (st.take mem (g:=794) (by decide) (by decide +kernel) (by decide +kernel))

theorem root0 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1 2 1 S) : False := node0 yb st

theorem root1 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 3 4 1 S) : False := node2 yb st

theorem root2 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 5 8 1 S) : False := node4 yb st

theorem root6 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 65 128 1 S) : False := node8 yb st

theorem root10 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 1025 2048 1 S) : False := node14 yb st

theorem root18 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 262145 524288 1 S) : False := node173 yb st

theorem root22 {b : ℕ} {S : Finset ℕ} (yb : 3125≤5^b) (st : State b 4194305 8388608 1 S) : False := node203 yb st

end StripCertificates

#print axioms StripCertificates.root0
#print axioms StripCertificates.root1
#print axioms StripCertificates.root2
#print axioms StripCertificates.root6
#print axioms StripCertificates.root10
#print axioms StripCertificates.root18
#print axioms StripCertificates.root22
