import DivisorClassCounts

/-! Exact block count for the 8-square threshold. -/
namespace CatalogBlocks8
open DivisorClassCounts
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private def rows0 : Rows := [(7,0)]
private theorem count0 : Block rows0 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows1 : Rows := [(21,0)]
private theorem count1 : Block rows1 21 1 :=
  split (p:=3) (A:=[]) (B:=rows0) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count0 (by decide +kernel)

private def rows2 : Rows := [(63,0)]
private theorem count2 : Block rows2 63 1 :=
  split (p:=3) (A:=[]) (B:=rows1) (t:=21) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count1 (by decide +kernel)

private def rows3 : Rows := [(189,0)]
private theorem count3 : Block rows3 189 1 :=
  split (p:=3) (A:=[]) (B:=rows2) (t:=63) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count2 (by decide +kernel)

private def rows4 : Rows := [(189,378)]
private theorem count4 : Block rows4 378 1 :=
  split (p:=2) (A:=rows3) (B:=[]) (t:=1) (u:=189) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count3 DivisorClassCounts.none (by decide +kernel)

private def rows5 : Rows := [(378,756)]
private theorem count5 : Block rows5 756 1 :=
  split (p:=2) (A:=[]) (B:=rows4) (t:=378) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count4 (by decide +kernel)

def rows : Rows := rows5
def period : ℕ := 756
def hits : ℕ := 1
theorem exact_blocks : Block rows period hits := count5
end CatalogBlocks8
#print axioms CatalogBlocks8.exact_blocks
