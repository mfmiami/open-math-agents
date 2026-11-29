import FiveResidueSieve

/-! The even five-exponents up to 10,000 have an explicit cover, regardless of the binary exponent. -/
namespace FiniteEvenFive
open PrimeCoordinates AxisCollisionCertificates

def prior (b : ℕ) := SieveProfiles.passes CoupledTable.five b && avoids FiniteAxisTable.five b
def test (b : ℕ) := prior b && FiveResidueSieve.passes b
def block (f : ℕ → Bool) (j : ℕ) := ((List.range 100).map (fun i ↦ 2*(100*j+i+1))).filter f
def values (f : ℕ → Bool) := (List.range 50).flatMap (block f)

theorem covers {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (even : Even b) (pos : 0<b) (cap : b≤10000) : b∈values test := by
  have old := passes_sound h same (z:=5) (x:=b) (Or.inr rfl) rfl _ CoupledTable.five_ok _ FiniteAxisTable.five_ok
  simp only [passesAll,Bool.and_eq_true] at old
  have ok : test b=true := by simp [test,prior,old.1.1,old.2,FiveResidueSieve.sound h same]
  obtain ⟨k,eq⟩ := even
  let i := k-1
  refine List.mem_flatMap.mpr ⟨i/100,List.mem_range.mpr (by dsimp [i]; omega),List.mem_filter.mpr ⟨?_,ok⟩⟩
  exact List.mem_map.mpr ⟨i%100,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by dsimp [i]; omega⟩

private def priorCounts : List ℕ := [4,16,17,18,12,17,15,14,14,17,18,18,22,16,22,18,18,17,15,19,22,19,20,23,19,19,22,19,20,22,18,18,19,23,18,21,18,20,18,19,22,17,24,13,19,20,19,22,15,20]
private theorem prior0 : (block prior 0).length=4 := by decide +kernel
private theorem prior1 : (block prior 1).length=16 := by decide +kernel
private theorem prior2 : (block prior 2).length=17 := by decide +kernel
private theorem prior3 : (block prior 3).length=18 := by decide +kernel
private theorem prior4 : (block prior 4).length=12 := by decide +kernel
private theorem prior5 : (block prior 5).length=17 := by decide +kernel
private theorem prior6 : (block prior 6).length=15 := by decide +kernel
private theorem prior7 : (block prior 7).length=14 := by decide +kernel
private theorem prior8 : (block prior 8).length=14 := by decide +kernel
private theorem prior9 : (block prior 9).length=17 := by decide +kernel
private theorem prior10 : (block prior 10).length=18 := by decide +kernel
private theorem prior11 : (block prior 11).length=18 := by decide +kernel
private theorem prior12 : (block prior 12).length=22 := by decide +kernel
private theorem prior13 : (block prior 13).length=16 := by decide +kernel
private theorem prior14 : (block prior 14).length=22 := by decide +kernel
private theorem prior15 : (block prior 15).length=18 := by decide +kernel
private theorem prior16 : (block prior 16).length=18 := by decide +kernel
private theorem prior17 : (block prior 17).length=17 := by decide +kernel
private theorem prior18 : (block prior 18).length=15 := by decide +kernel
private theorem prior19 : (block prior 19).length=19 := by decide +kernel
private theorem prior20 : (block prior 20).length=22 := by decide +kernel
private theorem prior21 : (block prior 21).length=19 := by decide +kernel
private theorem prior22 : (block prior 22).length=20 := by decide +kernel
private theorem prior23 : (block prior 23).length=23 := by decide +kernel
private theorem prior24 : (block prior 24).length=19 := by decide +kernel
private theorem prior25 : (block prior 25).length=19 := by decide +kernel
private theorem prior26 : (block prior 26).length=22 := by decide +kernel
private theorem prior27 : (block prior 27).length=19 := by decide +kernel
private theorem prior28 : (block prior 28).length=20 := by decide +kernel
private theorem prior29 : (block prior 29).length=22 := by decide +kernel
private theorem prior30 : (block prior 30).length=18 := by decide +kernel
private theorem prior31 : (block prior 31).length=18 := by decide +kernel
private theorem prior32 : (block prior 32).length=19 := by decide +kernel
private theorem prior33 : (block prior 33).length=23 := by decide +kernel
private theorem prior34 : (block prior 34).length=18 := by decide +kernel
private theorem prior35 : (block prior 35).length=21 := by decide +kernel
private theorem prior36 : (block prior 36).length=18 := by decide +kernel
private theorem prior37 : (block prior 37).length=20 := by decide +kernel
private theorem prior38 : (block prior 38).length=18 := by decide +kernel
private theorem prior39 : (block prior 39).length=19 := by decide +kernel
private theorem prior40 : (block prior 40).length=22 := by decide +kernel
private theorem prior41 : (block prior 41).length=17 := by decide +kernel
private theorem prior42 : (block prior 42).length=24 := by decide +kernel
private theorem prior43 : (block prior 43).length=13 := by decide +kernel
private theorem prior44 : (block prior 44).length=19 := by decide +kernel
private theorem prior45 : (block prior 45).length=20 := by decide +kernel
private theorem prior46 : (block prior 46).length=19 := by decide +kernel
private theorem prior47 : (block prior 47).length=22 := by decide +kernel
private theorem prior48 : (block prior 48).length=15 := by decide +kernel
private theorem prior49 : (block prior 49).length=20 := by decide +kernel

private theorem prior_blocks : (List.range 50).map (fun j ↦ (block prior j).length)=priorCounts := by
  change [(block prior 0).length,(block prior 1).length,(block prior 2).length,(block prior 3).length,(block prior 4).length,(block prior 5).length,(block prior 6).length,(block prior 7).length,(block prior 8).length,(block prior 9).length,(block prior 10).length,(block prior 11).length,(block prior 12).length,(block prior 13).length,(block prior 14).length,(block prior 15).length,(block prior 16).length,(block prior 17).length,(block prior 18).length,(block prior 19).length,(block prior 20).length,(block prior 21).length,(block prior 22).length,(block prior 23).length,(block prior 24).length,(block prior 25).length,(block prior 26).length,(block prior 27).length,(block prior 28).length,(block prior 29).length,(block prior 30).length,(block prior 31).length,(block prior 32).length,(block prior 33).length,(block prior 34).length,(block prior 35).length,(block prior 36).length,(block prior 37).length,(block prior 38).length,(block prior 39).length,(block prior 40).length,(block prior 41).length,(block prior 42).length,(block prior 43).length,(block prior 44).length,(block prior 45).length,(block prior 46).length,(block prior 47).length,(block prior 48).length,(block prior 49).length]=priorCounts
  rw [prior0,prior1,prior2,prior3,prior4,prior5,prior6,prior7,prior8,prior9,prior10,prior11,prior12,prior13,prior14,prior15,prior16,prior17,prior18,prior19,prior20,prior21,prior22,prior23,prior24,prior25,prior26,prior27,prior28,prior29,prior30,prior31,prior32,prior33,prior34,prior35,prior36,prior37,prior38,prior39,prior40,prior41,prior42,prior43,prior44,prior45,prior46,prior47,prior48,prior49]
  decide +kernel

theorem prior_count : (values prior).length=915 := by
  rw [values,List.length_flatMap,prior_blocks]; decide

private def testCounts : List ℕ := [3,16,15,17,12,17,15,13,13,17,14,15,16,14,17,11,12,13,11,17,15,14,16,16,15,14,19,14,12,18,13,13,14,19,15,17,18,15,11,12,17,12,20,6,15,15,14,17,12,15]
private theorem test0 : (block test 0).length=3 := by decide +kernel
private theorem test1 : (block test 1).length=16 := by decide +kernel
private theorem test2 : (block test 2).length=15 := by decide +kernel
private theorem test3 : (block test 3).length=17 := by decide +kernel
private theorem test4 : (block test 4).length=12 := by decide +kernel
private theorem test5 : (block test 5).length=17 := by decide +kernel
private theorem test6 : (block test 6).length=15 := by decide +kernel
private theorem test7 : (block test 7).length=13 := by decide +kernel
private theorem test8 : (block test 8).length=13 := by decide +kernel
private theorem test9 : (block test 9).length=17 := by decide +kernel
private theorem test10 : (block test 10).length=14 := by decide +kernel
private theorem test11 : (block test 11).length=15 := by decide +kernel
private theorem test12 : (block test 12).length=16 := by decide +kernel
private theorem test13 : (block test 13).length=14 := by decide +kernel
private theorem test14 : (block test 14).length=17 := by decide +kernel
private theorem test15 : (block test 15).length=11 := by decide +kernel
private theorem test16 : (block test 16).length=12 := by decide +kernel
private theorem test17 : (block test 17).length=13 := by decide +kernel
private theorem test18 : (block test 18).length=11 := by decide +kernel
private theorem test19 : (block test 19).length=17 := by decide +kernel
private theorem test20 : (block test 20).length=15 := by decide +kernel
private theorem test21 : (block test 21).length=14 := by decide +kernel
private theorem test22 : (block test 22).length=16 := by decide +kernel
private theorem test23 : (block test 23).length=16 := by decide +kernel
private theorem test24 : (block test 24).length=15 := by decide +kernel
private theorem test25 : (block test 25).length=14 := by decide +kernel
private theorem test26 : (block test 26).length=19 := by decide +kernel
private theorem test27 : (block test 27).length=14 := by decide +kernel
private theorem test28 : (block test 28).length=12 := by decide +kernel
private theorem test29 : (block test 29).length=18 := by decide +kernel
private theorem test30 : (block test 30).length=13 := by decide +kernel
private theorem test31 : (block test 31).length=13 := by decide +kernel
private theorem test32 : (block test 32).length=14 := by decide +kernel
private theorem test33 : (block test 33).length=19 := by decide +kernel
private theorem test34 : (block test 34).length=15 := by decide +kernel
private theorem test35 : (block test 35).length=17 := by decide +kernel
private theorem test36 : (block test 36).length=18 := by decide +kernel
private theorem test37 : (block test 37).length=15 := by decide +kernel
private theorem test38 : (block test 38).length=11 := by decide +kernel
private theorem test39 : (block test 39).length=12 := by decide +kernel
private theorem test40 : (block test 40).length=17 := by decide +kernel
private theorem test41 : (block test 41).length=12 := by decide +kernel
private theorem test42 : (block test 42).length=20 := by decide +kernel
private theorem test43 : (block test 43).length=6 := by decide +kernel
private theorem test44 : (block test 44).length=15 := by decide +kernel
private theorem test45 : (block test 45).length=15 := by decide +kernel
private theorem test46 : (block test 46).length=14 := by decide +kernel
private theorem test47 : (block test 47).length=17 := by decide +kernel
private theorem test48 : (block test 48).length=12 := by decide +kernel
private theorem test49 : (block test 49).length=15 := by decide +kernel

private theorem test_blocks : (List.range 50).map (fun j ↦ (block test j).length)=testCounts := by
  change [(block test 0).length,(block test 1).length,(block test 2).length,(block test 3).length,(block test 4).length,(block test 5).length,(block test 6).length,(block test 7).length,(block test 8).length,(block test 9).length,(block test 10).length,(block test 11).length,(block test 12).length,(block test 13).length,(block test 14).length,(block test 15).length,(block test 16).length,(block test 17).length,(block test 18).length,(block test 19).length,(block test 20).length,(block test 21).length,(block test 22).length,(block test 23).length,(block test 24).length,(block test 25).length,(block test 26).length,(block test 27).length,(block test 28).length,(block test 29).length,(block test 30).length,(block test 31).length,(block test 32).length,(block test 33).length,(block test 34).length,(block test 35).length,(block test 36).length,(block test 37).length,(block test 38).length,(block test 39).length,(block test 40).length,(block test 41).length,(block test 42).length,(block test 43).length,(block test 44).length,(block test 45).length,(block test 46).length,(block test 47).length,(block test 48).length,(block test 49).length]=testCounts
  rw [test0,test1,test2,test3,test4,test5,test6,test7,test8,test9,test10,test11,test12,test13,test14,test15,test16,test17,test18,test19,test20,test21,test22,test23,test24,test25,test26,test27,test28,test29,test30,test31,test32,test33,test34,test35,test36,test37,test38,test39,test40,test41,test42,test43,test44,test45,test46,test47,test48,test49]
  decide +kernel

theorem test_count : (values test).length=721 := by
  rw [values,List.length_flatMap,test_blocks]; decide

end FiniteEvenFive
#print axioms FiniteEvenFive.covers
#print axioms FiniteEvenFive.prior_count
#print axioms FiniteEvenFive.test_count
