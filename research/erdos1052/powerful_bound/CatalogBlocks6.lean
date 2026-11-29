import DivisorClassCounts

/-! Exact block count for the 6-square threshold. -/
namespace CatalogBlocks6
open DivisorClassCounts
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private def rows0 : Rows := [(13,0)]
private theorem count0 : Block rows0 13 1 :=
  split (p:=13) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows1 : Rows := [(11,0),(13,0)]
private theorem count1 : Block rows1 143 23 :=
  split (p:=11) (A:=rows0) (B:=[(1,0)]) (t:=1) (u:=13) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count0 DivisorClassCounts.all (by decide +kernel)

private def rows2 : Rows := [(77,0),(91,0)]
private theorem count2 : Block rows2 1001 23 :=
  split (p:=7) (A:=[]) (B:=rows1) (t:=143) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count1 (by decide +kernel)

private def rows3 : Rows := [(385,0),(455,0)]
private theorem count3 : Block rows3 5005 23 :=
  split (p:=5) (A:=[]) (B:=rows2) (t:=1001) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count2 (by decide +kernel)

private def rows4 : Rows := [(3,0)]
private theorem count4 : Block rows4 3 1 :=
  split (p:=3) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows5 : Rows := [(9,0)]
private theorem count5 : Block rows5 9 1 :=
  split (p:=3) (A:=[]) (B:=rows4) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count4 (by decide +kernel)

private def rows6 : Rows := [(7,0),(9,0)]
private theorem count6 : Block rows6 63 15 :=
  split (p:=7) (A:=rows5) (B:=[(1,0)]) (t:=1) (u:=9) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count5 DivisorClassCounts.all (by decide +kernel)

private def rows7 : Rows := [(35,0),(45,0)]
private theorem count7 : Block rows7 315 15 :=
  split (p:=5) (A:=[]) (B:=rows6) (t:=63) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count6 (by decide +kernel)

private def rows8 : Rows := [(105,0),(135,0),(385,0),(455,0)]
private theorem count8 : Block rows8 135135 2559 :=
  split (p:=3) (A:=rows3) (B:=rows7) (t:=9) (u:=143) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count3 count7 (by decide +kernel)

private def rows9 : Rows := [(315,0),(385,0),(405,0),(455,0)]
private theorem count9 : Block rows9 405405 3801 :=
  split (p:=3) (A:=rows3) (B:=rows8) (t:=27) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count3 count8 (by decide +kernel)

private def rows10 : Rows := [(17,0)]
private theorem count10 : Block rows10 17 1 :=
  split (p:=17) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows11 : Rows := [(13,0),(17,0)]
private theorem count11 : Block rows11 221 29 :=
  split (p:=13) (A:=rows10) (B:=[(1,0)]) (t:=1) (u:=17) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count10 DivisorClassCounts.all (by decide +kernel)

private def rows12 : Rows := [(11,0),(13,0),(17,0)]
private theorem count12 : Block rows12 2431 511 :=
  split (p:=11) (A:=rows11) (B:=[(1,0)]) (t:=1) (u:=221) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 DivisorClassCounts.all (by decide +kernel)

private def rows13 : Rows := [(7,0),(11,0),(13,0),(17,0)]
private theorem count13 : Block rows13 17017 5497 :=
  split (p:=7) (A:=rows12) (B:=[(1,0)]) (t:=1) (u:=2431) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count12 DivisorClassCounts.all (by decide +kernel)

private def rows14 : Rows := [(35,0),(55,0),(65,0),(85,0)]
private theorem count14 : Block rows14 85085 5497 :=
  split (p:=5) (A:=[]) (B:=rows13) (t:=17017) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count13 (by decide +kernel)

private def rows15 : Rows := [(23,0)]
private theorem count15 : Block rows15 23 1 :=
  split (p:=23) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows16 : Rows := [(17,0),(23,0)]
private theorem count16 : Block rows16 391 39 :=
  split (p:=17) (A:=rows15) (B:=[(1,0)]) (t:=1) (u:=23) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count15 DivisorClassCounts.all (by decide +kernel)

private def rows17 : Rows := [(13,0),(17,0),(23,0)]
private theorem count17 : Block rows17 5083 859 :=
  split (p:=13) (A:=rows16) (B:=[(1,0)]) (t:=1) (u:=391) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 DivisorClassCounts.all (by decide +kernel)

private def rows18 : Rows := [(7,0),(13,0),(17,0),(23,0)]
private theorem count18 : Block rows18 35581 10237 :=
  split (p:=7) (A:=rows17) (B:=[(1,0)]) (t:=1) (u:=5083) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count17 DivisorClassCounts.all (by decide +kernel)

private def rows19 : Rows := [(5,0),(7,0),(13,0),(17,0),(23,0)]
private theorem count19 : Block rows19 177905 76529 :=
  split (p:=5) (A:=rows18) (B:=[(1,0)]) (t:=1) (u:=35581) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count18 DivisorClassCounts.all (by decide +kernel)

private def rows20 : Rows := [(15,0),(21,0),(35,0),(39,0),(51,0),(55,0),(65,0),(69,0),(85,0)]
private theorem count20 : Block rows20 5870865 1094681 :=
  split (p:=3) (A:=rows14) (B:=rows19) (t:=23) (u:=11) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count14 count19 (by decide +kernel)

private def rows21 : Rows := [(45,0),(63,0),(105,0),(117,0),(153,0),(165,0),(195,0),(207,0),(255,0)]
private theorem count21 : Block rows21 17612595 1094681 :=
  split (p:=3) (A:=[]) (B:=rows20) (t:=5870865) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count20 (by decide +kernel)

private def rows22 : Rows := [(7,0)]
private theorem count22 : Block rows22 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows23 : Rows := [(35,0)]
private theorem count23 : Block rows23 35 1 :=
  split (p:=5) (A:=[]) (B:=rows22) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count22 (by decide +kernel)

private def rows24 : Rows := [(7,0),(13,0)]
private theorem count24 : Block rows24 91 19 :=
  split (p:=7) (A:=rows0) (B:=[(1,0)]) (t:=1) (u:=13) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count0 DivisorClassCounts.all (by decide +kernel)

private def rows25 : Rows := [(21,0),(35,0),(39,0)]
private theorem count25 : Block rows25 1365 121 :=
  split (p:=3) (A:=rows23) (B:=rows24) (t:=13) (u:=5) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count23 count24 (by decide +kernel)

private def rows26 : Rows := [(63,0),(105,0),(117,0)]
private theorem count26 : Block rows26 4095 121 :=
  split (p:=3) (A:=[]) (B:=rows25) (t:=1365) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count25 (by decide +kernel)

private def rows27 : Rows := [(21,0)]
private theorem count27 : Block rows27 21 1 :=
  split (p:=3) (A:=[]) (B:=rows22) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count22 (by decide +kernel)

private def rows28 : Rows := [(5,0),(21,0)]
private theorem count28 : Block rows28 105 25 :=
  split (p:=5) (A:=rows27) (B:=[(1,0)]) (t:=1) (u:=21) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count27 DivisorClassCounts.all (by decide +kernel)

private def rows29 : Rows := [(15,0),(63,0)]
private theorem count29 : Block rows29 315 25 :=
  split (p:=3) (A:=[]) (B:=rows28) (t:=105) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count28 (by decide +kernel)

private def rows30 : Rows := [(15,30),(45,90),(63,126)]
private theorem count30 : Block rows30 630 25 :=
  split (p:=2) (A:=rows29) (B:=[]) (t:=1) (u:=315) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count29 DivisorClassCounts.none (by decide +kernel)

private def rows31 : Rows := [(30,60),(63,126),(90,180),(105,210),(117,234),(126,252)]
private theorem count31 : Block rows31 16380 567 :=
  split (p:=2) (A:=rows26) (B:=rows30) (t:=2) (u:=13) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count26 count30 (by decide +kernel)

private def rows32 : Rows := [(45,90),(60,120),(63,126),(105,210),(117,234),(126,252),(135,270),(153,306),(165,330),(180,360),(189,378),(195,390),(207,414),(210,420),(225,450),(234,468),(252,504),(255,510)]
private theorem count32 : Block rows32 140900760 6817391 :=
  split (p:=2) (A:=rows21) (B:=rows31) (t:=4) (u:=4301) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count21 count31 (by decide +kernel)

private def rows33 : Rows := [(90,180),(120,240),(126,252),(210,420),(234,468),(252,504),(270,540),(306,612),(315,630),(330,660),(360,720),(378,756),(385,770),(390,780),(405,810),(414,828),(420,840),(450,900),(455,910),(468,936),(504,1008),(510,1020)]
private theorem count33 : Block rows33 2536213680 73246047 :=
  split (p:=2) (A:=rows9) (B:=rows32) (t:=3128) (u:=9) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count9 count32 (by decide +kernel)

def rows : Rows := rows33
def period : ℕ := 12681068400
def hits : ℕ := 366230235
theorem exact_blocks : Block rows period hits := by
  intro j
  have aligned := count33 (j*5)
  rw [Nat.mul_assoc,Nat.mul_assoc] at aligned
  exact aligned
end CatalogBlocks6
#print axioms CatalogBlocks6.exact_blocks
