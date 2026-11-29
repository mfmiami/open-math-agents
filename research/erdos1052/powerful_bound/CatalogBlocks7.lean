import DivisorClassCounts

/-! Exact block count for the 7-square threshold. -/
namespace CatalogBlocks7
open DivisorClassCounts
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private def rows0 : Rows := [(3,0)]
private theorem count0 : Block rows0 3 1 :=
  split (p:=3) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows1 : Rows := [(9,0)]
private theorem count1 : Block rows1 9 1 :=
  split (p:=3) (A:=[]) (B:=rows0) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count0 (by decide +kernel)

private def rows2 : Rows := [(7,0),(9,0)]
private theorem count2 : Block rows2 63 15 :=
  split (p:=7) (A:=rows1) (B:=[(1,0)]) (t:=1) (u:=9) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count1 DivisorClassCounts.all (by decide +kernel)

private def rows3 : Rows := [(35,0),(45,0)]
private theorem count3 : Block rows3 315 15 :=
  split (p:=5) (A:=[]) (B:=rows2) (t:=63) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count2 (by decide +kernel)

private def rows4 : Rows := [(105,0),(135,0)]
private theorem count4 : Block rows4 945 15 :=
  split (p:=3) (A:=[]) (B:=rows3) (t:=315) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count3 (by decide +kernel)

private def rows5 : Rows := [(315,0),(405,0)]
private theorem count5 : Block rows5 2835 15 :=
  split (p:=3) (A:=[]) (B:=rows4) (t:=945) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count4 (by decide +kernel)

private def rows6 : Rows := [(5,0)]
private theorem count6 : Block rows6 5 1 :=
  split (p:=5) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows7 : Rows := [(25,0)]
private theorem count7 : Block rows7 25 1 :=
  split (p:=5) (A:=[]) (B:=rows6) (t:=5) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count6 (by decide +kernel)

private def rows8 : Rows := [(15,0),(25,0)]
private theorem count8 : Block rows8 75 7 :=
  split (p:=3) (A:=rows7) (B:=rows6) (t:=1) (u:=5) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count7 count6 (by decide +kernel)

private def rows9 : Rows := [(7,0),(15,0),(25,0)]
private theorem count9 : Block rows9 525 117 :=
  split (p:=7) (A:=rows8) (B:=[(1,0)]) (t:=1) (u:=75) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count8 DivisorClassCounts.all (by decide +kernel)

private def rows10 : Rows := [(21,0),(45,0),(75,0)]
private theorem count10 : Block rows10 1575 117 :=
  split (p:=3) (A:=[]) (B:=rows9) (t:=525) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count9 (by decide +kernel)

private def rows11 : Rows := [(63,0),(135,0),(225,0)]
private theorem count11 : Block rows11 4725 117 :=
  split (p:=3) (A:=[]) (B:=rows10) (t:=1575) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count10 (by decide +kernel)

private def rows12 : Rows := [(7,0)]
private theorem count12 : Block rows12 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows13 : Rows := [(21,0)]
private theorem count13 : Block rows13 21 1 :=
  split (p:=3) (A:=[]) (B:=rows12) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count12 (by decide +kernel)

private def rows14 : Rows := [(63,0)]
private theorem count14 : Block rows14 63 1 :=
  split (p:=3) (A:=[]) (B:=rows13) (t:=21) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count13 (by decide +kernel)

private def rows15 : Rows := [(5,0),(7,0)]
private theorem count15 : Block rows15 35 11 :=
  split (p:=5) (A:=rows12) (B:=[(1,0)]) (t:=1) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count12 DivisorClassCounts.all (by decide +kernel)

private def rows16 : Rows := [(15,0),(21,0)]
private theorem count16 : Block rows16 105 11 :=
  split (p:=3) (A:=[]) (B:=rows15) (t:=35) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count15 (by decide +kernel)

private def rows17 : Rows := [(45,0),(63,0)]
private theorem count17 : Block rows17 315 11 :=
  split (p:=3) (A:=[]) (B:=rows16) (t:=105) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count16 (by decide +kernel)

private def rows18 : Rows := [(45,90),(63,126)]
private theorem count18 : Block rows18 630 11 :=
  split (p:=2) (A:=rows17) (B:=[]) (t:=1) (u:=315) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count17 DivisorClassCounts.none (by decide +kernel)

private def rows19 : Rows := [(63,126),(90,180),(126,252)]
private theorem count19 : Block rows19 1260 21 :=
  split (p:=2) (A:=rows14) (B:=rows18) (t:=10) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count14 count18 (by decide +kernel)

private def rows20 : Rows := [(63,126),(126,252),(135,270),(180,360),(189,378),(225,450),(252,504)]
private theorem count20 : Block rows20 37800 783 :=
  split (p:=2) (A:=rows11) (B:=rows19) (t:=4) (u:=15) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 count19 (by decide +kernel)

private def rows21 : Rows := [(126,252),(252,504),(270,540),(315,630),(360,720),(378,756),(405,810),(450,900),(504,1008)]
private theorem count21 : Block rows21 226800 2949 :=
  split (p:=2) (A:=rows5) (B:=rows20) (t:=40) (u:=3) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count5 count20 (by decide +kernel)

def rows : Rows := rows21
def period : ℕ := 226800
def hits : ℕ := 2949
theorem exact_blocks : Block rows period hits := count21
end CatalogBlocks7
#print axioms CatalogBlocks7.exact_blocks
