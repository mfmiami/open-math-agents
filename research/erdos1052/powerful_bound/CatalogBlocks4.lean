import DivisorClassCounts

/-! Exact block count for the 4-square threshold. -/
namespace CatalogBlocks4
open DivisorClassCounts
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private def rows0 : Rows := [(19,0)]
private theorem count0 : Block rows0 19 1 :=
  split (p:=19) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows1 : Rows := [(13,0),(19,0)]
private theorem count1 : Block rows1 247 31 :=
  split (p:=13) (A:=rows0) (B:=[(1,0)]) (t:=1) (u:=19) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count0 DivisorClassCounts.all (by decide +kernel)

private def rows2 : Rows := [(11,0),(13,0),(19,0)]
private theorem count2 : Block rows2 2717 557 :=
  split (p:=11) (A:=rows1) (B:=[(1,0)]) (t:=1) (u:=247) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count1 DivisorClassCounts.all (by decide +kernel)

private def rows3 : Rows := [(55,0),(65,0),(95,0)]
private theorem count3 : Block rows3 13585 557 :=
  split (p:=5) (A:=[]) (B:=rows2) (t:=2717) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count2 (by decide +kernel)

private def rows4 : Rows := [(275,0),(325,0),(475,0)]
private theorem count4 : Block rows4 67925 557 :=
  split (p:=5) (A:=[]) (B:=rows3) (t:=13585) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count3 (by decide +kernel)

private def rows5 : Rows := [(11,0)]
private theorem count5 : Block rows5 11 1 :=
  split (p:=11) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows6 : Rows := [(5,0),(11,0)]
private theorem count6 : Block rows6 55 15 :=
  split (p:=5) (A:=rows5) (B:=[(1,0)]) (t:=1) (u:=11) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count5 DivisorClassCounts.all (by decide +kernel)

private def rows7 : Rows := [(25,0),(55,0)]
private theorem count7 : Block rows7 275 15 :=
  split (p:=5) (A:=[]) (B:=rows6) (t:=55) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count6 (by decide +kernel)

private def rows8 : Rows := [(13,0),(25,0),(55,0)]
private theorem count8 : Block rows8 3575 455 :=
  split (p:=13) (A:=rows7) (B:=[(1,0)]) (t:=1) (u:=275) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count7 DivisorClassCounts.all (by decide +kernel)

private def rows9 : Rows := [(91,0),(175,0),(275,0),(325,0),(385,0),(475,0)]
private theorem count9 : Block rows9 475475 11987 :=
  split (p:=7) (A:=rows4) (B:=rows8) (t:=1) (u:=19) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count4 count8 (by decide +kernel)

private def rows10 : Rows := [(13,0)]
private theorem count10 : Block rows10 13 1 :=
  split (p:=13) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows11 : Rows := [(143,0)]
private theorem count11 : Block rows11 143 1 :=
  split (p:=11) (A:=[]) (B:=rows10) (t:=13) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count10 (by decide +kernel)

private def rows12 : Rows := [(23,0)]
private theorem count12 : Block rows12 23 1 :=
  split (p:=23) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows13 : Rows := [(19,0),(23,0)]
private theorem count13 : Block rows13 437 41 :=
  split (p:=19) (A:=rows12) (B:=[(1,0)]) (t:=1) (u:=23) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count12 DivisorClassCounts.all (by decide +kernel)

private def rows14 : Rows := [(13,0),(19,0),(23,0)]
private theorem count14 : Block rows14 5681 929 :=
  split (p:=13) (A:=rows13) (B:=[(1,0)]) (t:=1) (u:=437) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count13 DivisorClassCounts.all (by decide +kernel)

private def rows15 : Rows := [(11,0),(13,0),(19,0),(23,0)]
private theorem count15 : Block rows15 62491 14971 :=
  split (p:=11) (A:=rows14) (B:=[(1,0)]) (t:=1) (u:=5681) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count14 DivisorClassCounts.all (by decide +kernel)

private def rows16 : Rows := [(77,0),(91,0),(133,0),(143,0),(161,0)]
private theorem count16 : Block rows16 437437 17593 :=
  split (p:=7) (A:=rows11) (B:=rows15) (t:=437) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 count15 (by decide +kernel)

private def rows17 : Rows := [(37,0),(77,0),(91,0),(133,0),(143,0),(161,0)]
private theorem count17 : Block rows17 16185169 1070785 :=
  split (p:=37) (A:=rows16) (B:=[(1,0)]) (t:=1) (u:=437437) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 DivisorClassCounts.all (by decide +kernel)

private def rows18 : Rows := [(37,0)]
private theorem count18 : Block rows18 37 1 :=
  split (p:=37) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows19 : Rows := [(23,0),(37,0)]
private theorem count19 : Block rows19 851 59 :=
  split (p:=23) (A:=rows18) (B:=[(1,0)]) (t:=1) (u:=37) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count18 DivisorClassCounts.all (by decide +kernel)

private def rows20 : Rows := [(19,0),(23,0),(37,0)]
private theorem count20 : Block rows20 16169 1913 :=
  split (p:=19) (A:=rows19) (B:=[(1,0)]) (t:=1) (u:=851) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count19 DivisorClassCounts.all (by decide +kernel)

private def rows21 : Rows := [(13,0),(19,0),(23,0),(37,0)]
private theorem count21 : Block rows21 210197 39125 :=
  split (p:=13) (A:=rows20) (B:=[(1,0)]) (t:=1) (u:=16169) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count20 DivisorClassCounts.all (by decide +kernel)

private def rows22 : Rows := [(11,0),(13,0),(19,0),(23,0),(37,0)]
private theorem count22 : Block rows22 2312167 601447 :=
  split (p:=11) (A:=rows21) (B:=[(1,0)]) (t:=1) (u:=210197) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count21 DivisorClassCounts.all (by decide +kernel)

private def rows23 : Rows := [(7,0),(11,0),(13,0),(19,0),(23,0),(37,0)]
private theorem count23 : Block rows23 16185169 5920849 :=
  split (p:=7) (A:=rows22) (B:=[(1,0)]) (t:=1) (u:=2312167) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count22 DivisorClassCounts.all (by decide +kernel)

private def rows24 : Rows := [(35,0),(37,0),(55,0),(65,0),(77,0),(91,0),(95,0),(115,0),(133,0),(143,0),(161,0)]
private theorem count24 : Block rows24 80925845 10203989 :=
  split (p:=5) (A:=rows17) (B:=rows23) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count17 count23 (by decide +kernel)

private def rows25 : Rows := [(31,0),(35,0),(37,0),(55,0),(65,0),(77,0),(91,0),(95,0),(115,0),(133,0),(143,0),(161,0)]
private theorem count25 : Block rows25 2508701195 387045515 :=
  split (p:=31) (A:=rows24) (B:=[(1,0)]) (t:=1) (u:=80925845) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count24 DivisorClassCounts.all (by decide +kernel)

private def rows26 : Rows := [(13,0),(23,0)]
private theorem count26 : Block rows26 299 35 :=
  split (p:=13) (A:=rows12) (B:=[(1,0)]) (t:=1) (u:=23) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count12 DivisorClassCounts.all (by decide +kernel)

private def rows27 : Rows := [(11,0),(13,0),(23,0)]
private theorem count27 : Block rows27 3289 649 :=
  split (p:=11) (A:=rows26) (B:=[(1,0)]) (t:=1) (u:=299) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count26 DivisorClassCounts.all (by decide +kernel)

private def rows28 : Rows := [(7,0),(11,0),(13,0),(23,0)]
private theorem count28 : Block rows28 23023 7183 :=
  split (p:=7) (A:=rows27) (B:=[(1,0)]) (t:=1) (u:=3289) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count27 DivisorClassCounts.all (by decide +kernel)

private def rows29 : Rows := [(49,0),(77,0),(91,0),(143,0),(161,0)]
private theorem count29 : Block rows29 161161 8149 :=
  split (p:=7) (A:=rows11) (B:=rows28) (t:=161) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 count28 (by decide +kernel)

private def rows30 : Rows := [(41,0),(49,0),(77,0),(91,0),(143,0),(161,0)]
private theorem count30 : Block rows30 6607601 487121 :=
  split (p:=41) (A:=rows29) (B:=[(1,0)]) (t:=1) (u:=161161) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count29 DivisorClassCounts.all (by decide +kernel)

private def rows31 : Rows := [(37,0),(41,0),(49,0),(77,0),(91,0),(143,0),(161,0)]
private theorem count31 : Block rows31 244481237 24143957 :=
  split (p:=37) (A:=rows30) (B:=[(1,0)]) (t:=1) (u:=6607601) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count30 DivisorClassCounts.all (by decide +kernel)

private def rows32 : Rows := [(31,0),(37,0),(41,0),(49,0),(77,0),(91,0),(143,0),(161,0)]
private theorem count32 : Block rows32 7578918347 968799947 :=
  split (p:=31) (A:=rows31) (B:=[(1,0)]) (t:=1) (u:=244481237) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count31 DivisorClassCounts.all (by decide +kernel)

private def rows33 : Rows := [(41,0)]
private theorem count33 : Block rows33 41 1 :=
  split (p:=41) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows34 : Rows := [(37,0),(41,0)]
private theorem count34 : Block rows34 1517 77 :=
  split (p:=37) (A:=rows33) (B:=[(1,0)]) (t:=1) (u:=41) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count33 DivisorClassCounts.all (by decide +kernel)

private def rows35 : Rows := [(31,0),(37,0),(41,0)]
private theorem count35 : Block rows35 47027 3827 :=
  split (p:=31) (A:=rows34) (B:=[(1,0)]) (t:=1) (u:=1517) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count34 DivisorClassCounts.all (by decide +kernel)

private def rows36 : Rows := [(23,0),(31,0),(37,0),(41,0)]
private theorem count36 : Block rows36 1081621 131221 :=
  split (p:=23) (A:=rows35) (B:=[(1,0)]) (t:=1) (u:=47027) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count35 DivisorClassCounts.all (by decide +kernel)

private def rows37 : Rows := [(13,0),(23,0),(31,0),(37,0),(41,0)]
private theorem count37 : Block rows37 14061073 2656273 :=
  split (p:=13) (A:=rows36) (B:=[(1,0)]) (t:=1) (u:=1081621) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count36 DivisorClassCounts.all (by decide +kernel)

private def rows38 : Rows := [(11,0),(13,0),(23,0),(31,0),(37,0),(41,0)]
private theorem count38 : Block rows38 154671803 40623803 :=
  split (p:=11) (A:=rows37) (B:=[(1,0)]) (t:=1) (u:=14061073) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count37 DivisorClassCounts.all (by decide +kernel)

private def rows39 : Rows := [(7,0),(11,0),(13,0),(23,0),(31,0),(37,0),(41,0)]
private theorem count39 : Block rows39 1082702621 398414621 :=
  split (p:=7) (A:=rows38) (B:=[(1,0)]) (t:=1) (u:=154671803) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count38 DivisorClassCounts.all (by decide +kernel)

private def rows40 : Rows := [(5,0),(7,0),(11,0),(13,0),(23,0),(31,0),(37,0),(41,0)]
private theorem count40 : Block rows40 5413513105 2676361105 :=
  split (p:=5) (A:=rows39) (B:=[(1,0)]) (t:=1) (u:=1082702621) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count39 DivisorClassCounts.all (by decide +kernel)

private def rows41 : Rows := [(25,0),(31,0),(35,0),(37,0),(41,0),(49,0),(55,0),(65,0),(77,0),(91,0),(115,0),(143,0),(161,0)]
private theorem count41 : Block rows41 189472958675 38110526675 :=
  split (p:=5) (A:=rows32) (B:=rows40) (t:=5) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count32 count40 (by decide +kernel)

private def rows42 : Rows := [(19,0),(25,0),(31,0),(35,0),(37,0),(41,0),(49,0),(55,0),(65,0),(77,0),(91,0),(115,0),(143,0),(161,0)]
private theorem count42 : Block rows42 3599986214825 875462438825 :=
  split (p:=19) (A:=rows41) (B:=[(1,0)]) (t:=1) (u:=189472958675) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count41 DivisorClassCounts.all (by decide +kernel)

private def rows43 : Rows := [(19,0),(31,0),(37,0),(41,0)]
private theorem count43 : Block rows43 893513 115913 :=
  split (p:=19) (A:=rows35) (B:=[(1,0)]) (t:=1) (u:=47027) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count35 DivisorClassCounts.all (by decide +kernel)

private def rows44 : Rows := [(11,0),(19,0),(31,0),(37,0),(41,0)]
private theorem count44 : Block rows44 9828643 2052643 :=
  split (p:=11) (A:=rows43) (B:=[(1,0)]) (t:=1) (u:=893513) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count43 DivisorClassCounts.all (by decide +kernel)

private def rows45 : Rows := [(7,0),(11,0),(19,0),(31,0),(37,0),(41,0)]
private theorem count45 : Block rows45 68800501 22144501 :=
  split (p:=7) (A:=rows44) (B:=[(1,0)]) (t:=1) (u:=9828643) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count44 DivisorClassCounts.all (by decide +kernel)

private def rows46 : Rows := [(5,0),(7,0),(11,0),(19,0),(31,0),(37,0),(41,0)]
private theorem count46 : Block rows46 344002505 157378505 :=
  split (p:=5) (A:=rows45) (B:=[(1,0)]) (t:=1) (u:=68800501) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count45 DivisorClassCounts.all (by decide +kernel)

private def rows47 : Rows := [(3,0),(5,0),(7,0),(11,0),(19,0),(31,0),(37,0),(41,0)]
private theorem count47 : Block rows47 1032007515 658759515 :=
  split (p:=3) (A:=rows46) (B:=[(1,0)]) (t:=1) (u:=344002505) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count46 DivisorClassCounts.all (by decide +kernel)

private def rows48 : Rows := [(9,0),(15,0),(19,0),(21,0),(25,0),(31,0),(33,0),(35,0),(37,0),(41,0),(49,0),(55,0),(65,0),(77,0),(91,0),(115,0),(143,0),(161,0)]
private theorem count48 : Block rows48 32399875933425 12146692957425 :=
  split (p:=3) (A:=rows42) (B:=rows47) (t:=3) (u:=10465) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count42 count47 (by decide +kernel)

private def rows49 : Rows := [(27,0),(31,0),(35,0),(37,0),(45,0),(55,0),(57,0),(63,0),(65,0),(75,0),(77,0),(91,0),(95,0),(99,0),(115,0),(123,0),(133,0),(143,0),(147,0),(161,0)]
private theorem count49 : Block rows49 97199627800275 22144078609875 :=
  split (p:=3) (A:=rows25) (B:=rows48) (t:=12915) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count25 count48 (by decide +kernel)

private def rows50 : Rows := [(17,0),(27,0),(31,0),(35,0),(37,0),(45,0),(55,0),(57,0),(63,0),(65,0),(75,0),(77,0),(91,0),(95,0),(99,0),(115,0),(123,0),(133,0),(143,0),(147,0),(161,0)]
private theorem count50 : Block rows50 1652393672604675 451504885558275 :=
  split (p:=17) (A:=rows49) (B:=[(1,0)]) (t:=1) (u:=97199627800275) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count49 DivisorClassCounts.all (by decide +kernel)

private def rows51 : Rows := [(51,0),(81,0),(91,0),(93,0),(105,0),(111,0),(135,0),(165,0),(171,0),(175,0),(189,0),(195,0),(225,0),(231,0),(275,0),(285,0),(297,0),(325,0),(345,0),(369,0),(385,0),(399,0),(429,0),(441,0),(475,0),(483,0)]
private theorem count51 : Block rows51 4957181017814025 534820487655177 :=
  split (p:=3) (A:=rows9) (B:=rows50) (t:=3475248273) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count9 count50 (by decide +kernel)

private def rows52 : Rows := [(209,0)]
private theorem count52 : Block rows52 209 1 :=
  split (p:=11) (A:=[]) (B:=rows0) (t:=19) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count0 (by decide +kernel)

private def rows53 : Rows := [(29,0),(209,0)]
private theorem count53 : Block rows53 6061 237 :=
  split (p:=29) (A:=rows52) (B:=[(1,0)]) (t:=1) (u:=209) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count52 DivisorClassCounts.all (by decide +kernel)

private def rows54 : Rows := [(203,0),(209,0)]
private theorem count54 : Block rows54 42427 411 :=
  split (p:=7) (A:=rows52) (B:=rows53) (t:=29) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count52 count53 (by decide +kernel)

private def rows55 : Rows := [(37,0),(209,0)]
private theorem count55 : Block rows55 7733 245 :=
  split (p:=37) (A:=rows52) (B:=[(1,0)]) (t:=1) (u:=209) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count52 DivisorClassCounts.all (by decide +kernel)

private def rows56 : Rows := [(29,0),(37,0),(209,0)]
private theorem count56 : Block rows56 224257 14593 :=
  split (p:=29) (A:=rows55) (B:=[(1,0)]) (t:=1) (u:=7733) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count55 DivisorClassCounts.all (by decide +kernel)

private def rows57 : Rows := [(7,0),(29,0),(37,0),(209,0)]
private theorem count57 : Block rows57 1569799 311815 :=
  split (p:=7) (A:=rows56) (B:=[(1,0)]) (t:=1) (u:=224257) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count56 DivisorClassCounts.all (by decide +kernel)

private def rows58 : Rows := [(35,0),(145,0),(185,0),(203,0),(209,0)]
private theorem count58 : Block rows58 7848995 372643 :=
  split (p:=5) (A:=rows54) (B:=rows57) (t:=37) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count54 count57 (by decide +kernel)

private def rows59 : Rows := [(31,0),(35,0),(145,0),(185,0),(203,0),(209,0)]
private theorem count59 : Block rows59 243318845 19028285 :=
  split (p:=31) (A:=rows58) (B:=[(1,0)]) (t:=1) (u:=7848995) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count58 DivisorClassCounts.all (by decide +kernel)

private def rows60 : Rows := [(23,0),(31,0),(35,0),(145,0),(185,0),(203,0),(209,0)]
private theorem count60 : Block rows60 5596333435 661941115 :=
  split (p:=23) (A:=rows59) (B:=[(1,0)]) (t:=1) (u:=243318845) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count59 DivisorClassCounts.all (by decide +kernel)

private def rows61 : Rows := [(59,0)]
private theorem count61 : Block rows61 59 1 :=
  split (p:=59) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows62 : Rows := [(37,0),(59,0)]
private theorem count62 : Block rows62 2183 95 :=
  split (p:=37) (A:=rows61) (B:=[(1,0)]) (t:=1) (u:=59) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count61 DivisorClassCounts.all (by decide +kernel)

private def rows63 : Rows := [(31,0),(37,0),(59,0)]
private theorem count63 : Block rows63 67673 5033 :=
  split (p:=31) (A:=rows62) (B:=[(1,0)]) (t:=1) (u:=2183) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count62 DivisorClassCounts.all (by decide +kernel)

private def rows64 : Rows := [(29,0),(31,0),(37,0),(59,0)]
private theorem count64 : Block rows64 1962517 208597 :=
  split (p:=29) (A:=rows63) (B:=[(1,0)]) (t:=1) (u:=67673) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 DivisorClassCounts.all (by decide +kernel)

private def rows65 : Rows := [(5,0),(29,0),(31,0),(37,0),(59,0)]
private theorem count65 : Block rows65 9812585 2796905 :=
  split (p:=5) (A:=rows64) (B:=[(1,0)]) (t:=1) (u:=1962517) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count64 DivisorClassCounts.all (by decide +kernel)

private def rows66 : Rows := [(25,0),(31,0),(37,0),(59,0),(145,0)]
private theorem count66 : Block rows66 49062925 5716045 :=
  split (p:=5) (A:=rows63) (B:=rows65) (t:=145) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 count65 (by decide +kernel)

private def rows67 : Rows := [(23,0),(25,0),(31,0),(37,0),(59,0),(145,0)]
private theorem count67 : Block rows67 1128447275 174815915 :=
  split (p:=23) (A:=rows66) (B:=[(1,0)]) (t:=1) (u:=49062925) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count66 DivisorClassCounts.all (by decide +kernel)

private def rows68 : Rows := [(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(145,0)]
private theorem count68 : Block rows68 21440498225 4275133745 :=
  split (p:=19) (A:=rows67) (B:=[(1,0)]) (t:=1) (u:=1128447275) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count67 DivisorClassCounts.all (by decide +kernel)

private def rows69 : Rows := [(17,0),(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(145,0)]
private theorem count69 : Block rows69 364488469825 89842638145 :=
  split (p:=17) (A:=rows68) (B:=[(1,0)]) (t:=1) (u:=21440498225) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count68 DivisorClassCounts.all (by decide +kernel)

private def rows70 : Rows := [(3,0),(31,0),(37,0),(59,0)]
private theorem count70 : Block rows70 203019 77739 :=
  split (p:=3) (A:=rows63) (B:=[(1,0)]) (t:=1) (u:=67673) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 DivisorClassCounts.all (by decide +kernel)

private def rows71 : Rows := [(9,0),(31,0),(37,0),(59,0)]
private theorem count71 : Block rows71 609057 107937 :=
  split (p:=3) (A:=rows63) (B:=rows70) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 count70 (by decide +kernel)

private def rows72 : Rows := [(27,0),(31,0),(37,0),(59,0)]
private theorem count72 : Block rows72 1827171 198531 :=
  split (p:=3) (A:=rows63) (B:=rows71) (t:=9) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 count71 (by decide +kernel)

private def rows73 : Rows := [(23,0),(27,0),(31,0),(37,0),(59,0)]
private theorem count73 : Block rows73 42024933 6194853 :=
  split (p:=23) (A:=rows72) (B:=[(1,0)]) (t:=1) (u:=1827171) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count72 DivisorClassCounts.all (by decide +kernel)

private def rows74 : Rows := [(19,0),(23,0),(27,0),(31,0),(37,0),(59,0)]
private theorem count74 : Block rows74 798473727 153532287 :=
  split (p:=19) (A:=rows73) (B:=[(1,0)]) (t:=1) (u:=42024933) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count73 DivisorClassCounts.all (by decide +kernel)

private def rows75 : Rows := [(17,0),(19,0),(23,0),(27,0),(31,0),(37,0),(59,0)]
private theorem count75 : Block rows75 13574053359 3254990319 :=
  split (p:=17) (A:=rows74) (B:=[(1,0)]) (t:=1) (u:=798473727) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count74 DivisorClassCounts.all (by decide +kernel)

private def rows76 : Rows := [(5,0),(17,0),(19,0),(23,0),(27,0),(31,0),(37,0),(59,0)]
private theorem count76 : Block rows76 67870266795 26594014635 :=
  split (p:=5) (A:=rows75) (B:=[(1,0)]) (t:=1) (u:=13574053359) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count75 DivisorClassCounts.all (by decide +kernel)

private def rows77 : Rows := [(15,0),(17,0),(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(81,0),(145,0)]
private theorem count77 : Block rows77 29523566055825 8707634581905 :=
  split (p:=3) (A:=rows69) (B:=rows76) (t:=27) (u:=145) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count69 count76 (by decide +kernel)

private def rows78 : Rows := [(13,0),(15,0),(17,0),(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(81,0),(145,0)]
private theorem count78 : Block rows78 383806358725725 134015181038685 :=
  split (p:=13) (A:=rows77) (B:=[(1,0)]) (t:=1) (u:=29523566055825) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count77 DivisorClassCounts.all (by decide +kernel)

private def rows79 : Rows := [(11,0),(13,0),(15,0),(17,0),(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(81,0),(145,0)]
private theorem count79 : Block rows79 4221869945982975 1723958169112575 :=
  split (p:=11) (A:=rows78) (B:=[(1,0)]) (t:=1) (u:=383806358725725) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count78 DivisorClassCounts.all (by decide +kernel)

private def rows80 : Rows := [(7,0),(11,0),(13,0),(15,0),(17,0),(19,0),(23,0),(25,0),(31,0),(37,0),(59,0),(81,0),(145,0)]
private theorem count80 : Block rows80 29553089621880825 14565618960658425 :=
  split (p:=7) (A:=rows79) (B:=[(1,0)]) (t:=1) (u:=4221869945982975) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count79 DivisorClassCounts.all (by decide +kernel)

private def rows81 : Rows := [(21,0),(23,0),(31,0),(33,0),(35,0),(39,0),(45,0),(51,0),(57,0),(75,0),(111,0),(145,0),(177,0),(185,0),(203,0),(209,0),(243,0)]
private theorem count81 : Block rows81 88659268865642475 21556769621431275 :=
  split (p:=3) (A:=rows60) (B:=rows80) (t:=5280795) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count60 count80 (by decide +kernel)

private def rows82 : Rows := [(91,0)]
private theorem count82 : Block rows82 91 1 :=
  split (p:=7) (A:=[]) (B:=rows10) (t:=13) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count10 (by decide +kernel)

private def rows83 : Rows := [(17,0)]
private theorem count83 : Block rows83 17 1 :=
  split (p:=17) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows84 : Rows := [(13,0),(17,0)]
private theorem count84 : Block rows84 221 29 :=
  split (p:=13) (A:=rows83) (B:=[(1,0)]) (t:=1) (u:=17) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count83 DivisorClassCounts.all (by decide +kernel)

private def rows85 : Rows := [(65,0),(85,0),(91,0)]
private theorem count85 : Block rows85 7735 271 :=
  split (p:=5) (A:=rows82) (B:=rows84) (t:=17) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count82 count84 (by decide +kernel)

private def rows86 : Rows := [(11,0),(17,0)]
private theorem count86 : Block rows86 187 27 :=
  split (p:=11) (A:=rows83) (B:=[(1,0)]) (t:=1) (u:=17) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count83 DivisorClassCounts.all (by decide +kernel)

private def rows87 : Rows := [(11,0),(13,0),(17,0)]
private theorem count87 : Block rows87 2431 511 :=
  split (p:=11) (A:=rows84) (B:=[(1,0)]) (t:=1) (u:=221) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count84 DivisorClassCounts.all (by decide +kernel)

private def rows88 : Rows := [(3,0),(11,0),(13,0),(17,0)]
private theorem count88 : Block rows88 7293 3453 :=
  split (p:=3) (A:=rows87) (B:=[(1,0)]) (t:=1) (u:=2431) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count87 DivisorClassCounts.all (by decide +kernel)

private def rows89 : Rows := [(9,0),(11,0),(17,0),(39,0)]
private theorem count89 : Block rows89 21879 5559 :=
  split (p:=3) (A:=rows86) (B:=rows88) (t:=39) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count86 count88 (by decide +kernel)

private def rows90 : Rows := [(7,0),(9,0),(11,0),(17,0),(39,0)]
private theorem count90 : Block rows90 153153 55233 :=
  split (p:=7) (A:=rows89) (B:=[(1,0)]) (t:=1) (u:=21879) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count89 DivisorClassCounts.all (by decide +kernel)

private def rows91 : Rows := [(5,0),(7,0),(9,0),(11,0),(17,0),(39,0)]
private theorem count91 : Block rows91 765765 374085 :=
  split (p:=5) (A:=rows90) (B:=[(1,0)]) (t:=1) (u:=153153) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count90 DivisorClassCounts.all (by decide +kernel)

private def rows92 : Rows := [(15,0),(21,0),(27,0),(33,0),(51,0),(65,0),(85,0),(91,0),(117,0)]
private theorem count92 : Block rows92 2297295 427743 :=
  split (p:=3) (A:=rows85) (B:=rows91) (t:=99) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count85 count91 (by decide +kernel)

private def rows93 : Rows := [(7,0)]
private theorem count93 : Block rows93 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows94 : Rows := [(35,0)]
private theorem count94 : Block rows94 35 1 :=
  split (p:=5) (A:=[]) (B:=rows93) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count93 (by decide +kernel)

private def rows95 : Rows := [(7,0),(13,0),(19,0)]
private theorem count95 : Block rows95 1729 433 :=
  split (p:=7) (A:=rows1) (B:=[(1,0)]) (t:=1) (u:=247) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count1 DivisorClassCounts.all (by decide +kernel)

private def rows96 : Rows := [(5,0),(7,0),(13,0),(19,0)]
private theorem count96 : Block rows96 8645 3461 :=
  split (p:=5) (A:=rows95) (B:=[(1,0)]) (t:=1) (u:=1729) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count95 DivisorClassCounts.all (by decide +kernel)

private def rows97 : Rows := [(3,0),(5,0),(7,0),(13,0),(19,0)]
private theorem count97 : Block rows97 25935 15567 :=
  split (p:=3) (A:=rows96) (B:=[(1,0)]) (t:=1) (u:=8645) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count96 DivisorClassCounts.all (by decide +kernel)

private def rows98 : Rows := [(9,0),(15,0),(21,0),(35,0),(39,0),(57,0)]
private theorem count98 : Block rows98 77805 17049 :=
  split (p:=3) (A:=rows94) (B:=rows97) (t:=741) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count94 count97 (by decide +kernel)

private def rows99 : Rows := [(9,18),(15,30),(21,42),(35,70),(39,78),(45,90),(57,114),(63,126)]
private theorem count99 : Block rows99 155610 17049 :=
  split (p:=2) (A:=rows98) (B:=[]) (t:=1) (u:=77805) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count98 DivisorClassCounts.none (by decide +kernel)

private def rows100 : Rows := [(15,30),(18,36),(21,42),(27,54),(30,60),(33,66),(42,84),(45,90),(51,102),(63,126),(65,130),(70,140),(78,156),(81,162),(85,170),(90,180),(91,182),(99,198),(105,210),(114,228),(117,234),(126,252)]
private theorem count100 : Block rows100 174594420 25818723 :=
  split (p:=2) (A:=rows92) (B:=rows99) (t:=38) (u:=561) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count92 count99 (by decide +kernel)

private def rows101 : Rows := [(21,42),(23,46),(30,60),(31,62),(33,66),(35,70),(36,72),(39,78),(42,84),(45,90),(51,102),(54,108),(57,114),(60,120),(63,126),(66,132),(75,150),(84,168),(90,180),(102,204),(105,210),(111,222),(117,234),(126,252),(130,260),(135,270),(140,280),(145,290),(153,306),(156,312),(161,322),(162,324),(165,330),(170,340),(175,350),(177,354),(180,360),(182,364),(185,370),(189,378),(195,390),(198,396),(203,406),(207,414),(209,418),(210,420),(217,434),(225,450),(228,456),(231,462),(234,468),(243,486),(252,504),(253,506),(255,510)]
private theorem count101 : Block rows101 709274150925139800 138670200189718785 :=
  split (p:=2) (A:=rows81) (B:=rows100) (t:=4) (u:=2031205095) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count81 count100 (by decide +kernel)

private def rows102 : Rows := [(42,84),(46,92),(51,102),(60,120),(62,124),(66,132),(70,140),(72,144),(78,156),(81,162),(84,168),(90,180),(91,182),(93,186),(102,204),(105,210),(108,216),(111,222),(114,228),(120,240),(126,252),(132,264),(135,270),(150,300),(165,330),(168,336),(171,342),(175,350),(180,360),(189,378),(195,390),(204,408),(210,420),(222,444),(225,450),(231,462),(234,468),(252,504),(255,510),(260,520),(270,540),(273,546),(275,550),(280,560),(285,570),(290,580),(297,594),(306,612),(312,624),(315,630),(322,644),(324,648),(325,650),(330,660),(340,680),(345,690),(350,700),(354,708),(360,720),(364,728),(369,738),(370,740),(378,756),(385,770),(390,780),(396,792),(399,798),(405,810),(406,812),(414,828),(418,836),(420,840),(429,858),(434,868),(441,882),(450,900),(455,910),(456,912),(462,924),(468,936),(475,950),(483,966),(486,972),(495,990),(504,1008),(506,1012),(510,1020)]
private theorem count102 : Block rows102 407123362631030245200 61760215959521479623 :=
  split (p:=2) (A:=rows51) (B:=rows101) (t:=41064) (u:=287) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count51 count101 (by decide +kernel)

def rows : Rows := rows102
def period : ℕ := 407123362631030245200
def hits : ℕ := 61760215959521479623
theorem exact_blocks : Block rows period hits := count102
end CatalogBlocks4
#print axioms CatalogBlocks4.exact_blocks
