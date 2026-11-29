import DivisorClassCounts

/-! Exact block count for the 5-square threshold. -/
namespace CatalogBlocks5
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

private def rows3 : Rows := [(11,0)]
private theorem count3 : Block rows3 11 1 :=
  split (p:=11) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows4 : Rows := [(77,0)]
private theorem count4 : Block rows4 77 1 :=
  split (p:=7) (A:=[]) (B:=rows3) (t:=11) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count3 (by decide +kernel)

private def rows5 : Rows := [(13,0),(77,0)]
private theorem count5 : Block rows5 1001 89 :=
  split (p:=13) (A:=rows4) (B:=[(1,0)]) (t:=1) (u:=77) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count4 DivisorClassCounts.all (by decide +kernel)

private def rows6 : Rows := [(65,0),(77,0),(91,0)]
private theorem count6 : Block rows6 5005 181 :=
  split (p:=5) (A:=rows2) (B:=rows5) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count2 count5 (by decide +kernel)

private def rows7 : Rows := [(325,0),(385,0),(455,0)]
private theorem count7 : Block rows7 25025 181 :=
  split (p:=5) (A:=[]) (B:=rows6) (t:=5005) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count6 (by decide +kernel)

private def rows8 : Rows := [(7,0)]
private theorem count8 : Block rows8 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows9 : Rows := [(21,0)]
private theorem count9 : Block rows9 21 1 :=
  split (p:=3) (A:=[]) (B:=rows8) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count8 (by decide +kernel)

private def rows10 : Rows := [(19,0),(21,0)]
private theorem count10 : Block rows10 399 39 :=
  split (p:=19) (A:=rows9) (B:=[(1,0)]) (t:=1) (u:=21) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count9 DivisorClassCounts.all (by decide +kernel)

private def rows11 : Rows := [(13,0),(19,0),(21,0)]
private theorem count11 : Block rows11 5187 867 :=
  split (p:=13) (A:=rows10) (B:=[(1,0)]) (t:=1) (u:=399) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count10 DivisorClassCounts.all (by decide +kernel)

private def rows12 : Rows := [(11,0),(13,0),(19,0),(21,0)]
private theorem count12 : Block rows12 57057 13857 :=
  split (p:=11) (A:=rows11) (B:=[(1,0)]) (t:=1) (u:=5187) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 DivisorClassCounts.all (by decide +kernel)

private def rows13 : Rows := [(77,0),(91,0),(133,0),(147,0)]
private theorem count13 : Block rows13 399399 13857 :=
  split (p:=7) (A:=[]) (B:=rows12) (t:=57057) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count12 (by decide +kernel)

private def rows14 : Rows := [(19,0)]
private theorem count14 : Block rows14 19 1 :=
  split (p:=19) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows15 : Rows := [(17,0),(19,0)]
private theorem count15 : Block rows15 323 35 :=
  split (p:=17) (A:=rows14) (B:=[(1,0)]) (t:=1) (u:=19) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count14 DivisorClassCounts.all (by decide +kernel)

private def rows16 : Rows := [(13,0),(17,0),(19,0)]
private theorem count16 : Block rows16 4199 743 :=
  split (p:=13) (A:=rows15) (B:=[(1,0)]) (t:=1) (u:=323) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count15 DivisorClassCounts.all (by decide +kernel)

private def rows17 : Rows := [(11,0),(13,0),(17,0),(19,0)]
private theorem count17 : Block rows17 46189 11629 :=
  split (p:=11) (A:=rows16) (B:=[(1,0)]) (t:=1) (u:=4199) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 DivisorClassCounts.all (by decide +kernel)

private def rows18 : Rows := [(3,0),(11,0),(13,0),(17,0),(19,0)]
private theorem count18 : Block rows18 138567 69447 :=
  split (p:=3) (A:=rows17) (B:=[(1,0)]) (t:=1) (u:=46189) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count17 DivisorClassCounts.all (by decide +kernel)

private def rows19 : Rows := [(9,0),(13,0),(17,0),(19,0),(33,0)]
private theorem count19 : Block rows19 415701 118485 :=
  split (p:=3) (A:=rows16) (B:=rows18) (t:=33) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 count18 (by decide +kernel)

private def rows20 : Rows := [(7,0),(9,0),(13,0),(17,0),(19,0),(33,0)]
private theorem count20 : Block rows20 2909907 1126611 :=
  split (p:=7) (A:=rows19) (B:=[(1,0)]) (t:=1) (u:=415701) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count19 DivisorClassCounts.all (by decide +kernel)

private def rows21 : Rows := [(35,0),(45,0),(65,0),(77,0),(85,0),(91,0),(95,0),(133,0),(147,0),(165,0)]
private theorem count21 : Block rows21 101846745 10713105 :=
  split (p:=5) (A:=rows13) (B:=rows20) (t:=51) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count13 count20 (by decide +kernel)

private def rows22 : Rows := [(105,0),(135,0),(195,0),(231,0),(255,0),(273,0),(285,0),(325,0),(385,0),(399,0),(441,0),(455,0),(495,0)]
private theorem count22 : Block rows22 1527701175 60931863 :=
  split (p:=3) (A:=rows7) (B:=rows21) (t:=20349) (u:=5) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count7 count21 (by decide +kernel)

private def rows23 : Rows := [(23,0)]
private theorem count23 : Block rows23 23 1 :=
  split (p:=23) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows24 : Rows := [(253,0)]
private theorem count24 : Block rows24 253 1 :=
  split (p:=11) (A:=[]) (B:=rows23) (t:=23) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count23 (by decide +kernel)

private def rows25 : Rows := [(31,0)]
private theorem count25 : Block rows25 31 1 :=
  split (p:=31) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows26 : Rows := [(5,0),(31,0)]
private theorem count26 : Block rows26 155 35 :=
  split (p:=5) (A:=rows25) (B:=[(1,0)]) (t:=1) (u:=31) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count25 DivisorClassCounts.all (by decide +kernel)

private def rows27 : Rows := [(25,0),(31,0)]
private theorem count27 : Block rows27 775 55 :=
  split (p:=5) (A:=rows25) (B:=rows26) (t:=5) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count25 count26 (by decide +kernel)

private def rows28 : Rows := [(23,0),(25,0),(31,0)]
private theorem count28 : Block rows28 17825 1985 :=
  split (p:=23) (A:=rows27) (B:=[(1,0)]) (t:=1) (u:=775) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count27 DivisorClassCounts.all (by decide +kernel)

private def rows29 : Rows := [(161,0),(175,0),(217,0),(253,0)]
private theorem count29 : Block rows29 1372525 26485 :=
  split (p:=7) (A:=rows24) (B:=rows28) (t:=775) (u:=11) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count24 count28 (by decide +kernel)

private def rows30 : Rows := [(23,0),(31,0)]
private theorem count30 : Block rows30 713 53 :=
  split (p:=23) (A:=rows25) (B:=[(1,0)]) (t:=1) (u:=31) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count25 DivisorClassCounts.all (by decide +kernel)

private def rows31 : Rows := [(11,0),(23,0),(31,0)]
private theorem count31 : Block rows31 7843 1243 :=
  split (p:=11) (A:=rows30) (B:=[(1,0)]) (t:=1) (u:=713) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count30 DivisorClassCounts.all (by decide +kernel)

private def rows32 : Rows := [(77,0),(161,0),(217,0),(253,0)]
private theorem count32 : Block rows32 54901 1429 :=
  split (p:=7) (A:=rows24) (B:=rows31) (t:=31) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count24 count31 (by decide +kernel)

private def rows33 : Rows := [(17,0)]
private theorem count33 : Block rows33 17 1 :=
  split (p:=17) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows34 : Rows := [(11,0),(17,0)]
private theorem count34 : Block rows34 187 27 :=
  split (p:=11) (A:=rows33) (B:=[(1,0)]) (t:=1) (u:=17) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count33 DivisorClassCounts.all (by decide +kernel)

private def rows35 : Rows := [(7,0),(11,0),(17,0)]
private theorem count35 : Block rows35 1309 349 :=
  split (p:=7) (A:=rows34) (B:=[(1,0)]) (t:=1) (u:=187) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count34 DivisorClassCounts.all (by decide +kernel)

private def rows36 : Rows := [(35,0),(55,0),(77,0),(85,0),(161,0),(217,0),(253,0)]
private theorem count36 : Block rows36 4666585 346009 :=
  split (p:=5) (A:=rows32) (B:=rows35) (t:=17) (u:=713) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count32 count35 (by decide +kernel)

private def rows37 : Rows := [(19,0),(35,0),(55,0),(77,0),(85,0),(161,0),(217,0),(253,0)]
private theorem count37 : Block rows37 88665115 10894747 :=
  split (p:=19) (A:=rows36) (B:=[(1,0)]) (t:=1) (u:=4666585) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count36 DivisorClassCounts.all (by decide +kernel)

private def rows38 : Rows := [(3,0)]
private theorem count38 : Block rows38 3 1 :=
  split (p:=3) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows39 : Rows := [(9,0)]
private theorem count39 : Block rows39 9 1 :=
  split (p:=3) (A:=[]) (B:=rows38) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count38 (by decide +kernel)

private def rows40 : Rows := [(27,0)]
private theorem count40 : Block rows40 27 1 :=
  split (p:=3) (A:=[]) (B:=rows39) (t:=9) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count39 (by decide +kernel)

private def rows41 : Rows := [(23,0),(27,0)]
private theorem count41 : Block rows41 621 49 :=
  split (p:=23) (A:=rows40) (B:=[(1,0)]) (t:=1) (u:=27) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count40 DivisorClassCounts.all (by decide +kernel)

private def rows42 : Rows := [(19,0),(23,0),(27,0)]
private theorem count42 : Block rows42 11799 1503 :=
  split (p:=19) (A:=rows41) (B:=[(1,0)]) (t:=1) (u:=621) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count41 DivisorClassCounts.all (by decide +kernel)

private def rows43 : Rows := [(17,0),(19,0),(23,0),(27,0)]
private theorem count43 : Block rows43 200583 35847 :=
  split (p:=17) (A:=rows42) (B:=[(1,0)]) (t:=1) (u:=11799) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count42 DivisorClassCounts.all (by decide +kernel)

private def rows44 : Rows := [(7,0),(17,0),(19,0),(23,0),(27,0)]
private theorem count44 : Block rows44 1404081 415665 :=
  split (p:=7) (A:=rows43) (B:=[(1,0)]) (t:=1) (u:=200583) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count43 DivisorClassCounts.all (by decide +kernel)

private def rows45 : Rows := [(5,0),(7,0),(17,0),(19,0),(23,0),(27,0)]
private theorem count45 : Block rows45 7020405 3066741 :=
  split (p:=5) (A:=rows44) (B:=[(1,0)]) (t:=1) (u:=1404081) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count44 DivisorClassCounts.all (by decide +kernel)

private def rows46 : Rows := [(15,0),(19,0),(21,0),(35,0),(51,0),(55,0),(69,0),(77,0),(81,0),(85,0),(161,0),(217,0),(253,0)]
private theorem count46 : Block rows46 7181874315 1634075019 :=
  split (p:=3) (A:=rows37) (B:=rows45) (t:=27) (u:=341) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count37 count45 (by decide +kernel)

private def rows47 : Rows := [(13,0),(15,0),(19,0),(21,0),(35,0),(51,0),(55,0),(69,0),(77,0),(81,0),(85,0),(161,0),(217,0),(253,0)]
private theorem count47 : Block rows47 93364366095 26790774543 :=
  split (p:=13) (A:=rows46) (B:=[(1,0)]) (t:=1) (u:=7181874315) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count46 DivisorClassCounts.all (by decide +kernel)

private def rows48 : Rows := [(39,0),(45,0),(57,0),(63,0),(105,0),(153,0),(161,0),(165,0),(175,0),(207,0),(217,0),(231,0),(243,0),(253,0),(255,0)]
private theorem count48 : Block rows48 1400465491425 151969976145 :=
  split (p:=3) (A:=rows29) (B:=rows47) (t:=340119) (u:=5) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count29 count47 (by decide +kernel)

private def rows49 : Rows := [(35,0)]
private theorem count49 : Block rows49 35 1 :=
  split (p:=5) (A:=[]) (B:=rows8) (t:=7) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count8 (by decide +kernel)

private def rows50 : Rows := [(3,0),(11,0),(13,0)]
private theorem count50 : Block rows50 429 189 :=
  split (p:=3) (A:=rows1) (B:=[(1,0)]) (t:=1) (u:=143) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count1 DivisorClassCounts.all (by decide +kernel)

private def rows51 : Rows := [(9,0),(11,0),(13,0)]
private theorem count51 : Block rows51 1287 327 :=
  split (p:=3) (A:=rows1) (B:=rows50) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count1 count50 (by decide +kernel)

private def rows52 : Rows := [(7,0),(9,0),(11,0),(13,0)]
private theorem count52 : Block rows52 9009 3249 :=
  split (p:=7) (A:=rows51) (B:=[(1,0)]) (t:=1) (u:=1287) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count51 DivisorClassCounts.all (by decide +kernel)

private def rows53 : Rows := [(5,0),(7,0),(9,0),(11,0),(13,0)]
private theorem count53 : Block rows53 45045 22005 :=
  split (p:=5) (A:=rows52) (B:=[(1,0)]) (t:=1) (u:=9009) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count52 DivisorClassCounts.all (by decide +kernel)

private def rows54 : Rows := [(15,0),(21,0),(27,0),(33,0),(35,0),(39,0)]
private theorem count54 : Block rows54 135135 24579 :=
  split (p:=3) (A:=rows49) (B:=rows53) (t:=1287) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count49 count53 (by decide +kernel)

private def rows55 : Rows := [(45,0),(63,0),(81,0),(99,0),(105,0),(117,0)]
private theorem count55 : Block rows55 405405 24579 :=
  split (p:=3) (A:=[]) (B:=rows54) (t:=135135) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count54 (by decide +kernel)

private def rows56 : Rows := [(5,0),(7,0)]
private theorem count56 : Block rows56 35 11 :=
  split (p:=5) (A:=rows8) (B:=[(1,0)]) (t:=1) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count8 DivisorClassCounts.all (by decide +kernel)

private def rows57 : Rows := [(3,0),(5,0),(7,0)]
private theorem count57 : Block rows57 105 57 :=
  split (p:=3) (A:=rows56) (B:=[(1,0)]) (t:=1) (u:=35) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count56 DivisorClassCounts.all (by decide +kernel)

private def rows58 : Rows := [(9,0),(15,0),(21,0)]
private theorem count58 : Block rows58 315 57 :=
  split (p:=3) (A:=[]) (B:=rows57) (t:=105) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count57 (by decide +kernel)

private def rows59 : Rows := [(9,18),(15,30),(21,42),(45,90),(63,126)]
private theorem count59 : Block rows59 630 57 :=
  split (p:=2) (A:=rows58) (B:=[]) (t:=1) (u:=315) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count58 DivisorClassCounts.none (by decide +kernel)

private def rows60 : Rows := [(18,36),(30,60),(42,84),(45,90),(63,126),(81,162),(90,180),(99,198),(105,210),(117,234),(126,252)]
private theorem count60 : Block rows60 1621620 122517 :=
  split (p:=2) (A:=rows55) (B:=rows59) (t:=2) (u:=1287) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count55 count59 (by decide +kernel)

private def rows61 : Rows := [(36,72),(39,78),(45,90),(57,114),(60,120),(63,126),(84,168),(90,180),(105,210),(117,234),(126,252),(135,270),(153,306),(161,322),(162,324),(165,330),(175,350),(180,360),(189,378),(195,390),(198,396),(207,414),(210,420),(217,434),(225,450),(231,462),(234,468),(243,486),(252,504),(253,506),(255,510)]
private theorem count61 : Block rows61 11203723931400 1031113043325 :=
  split (p:=2) (A:=rows48) (B:=rows60) (t:=4) (u:=3454485) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count48 count60 (by decide +kernel)

private def rows62 : Rows := [(72,144),(78,156),(90,180),(105,210),(114,228),(120,240),(126,252),(135,270),(168,336),(180,360),(195,390),(210,420),(231,462),(234,468),(252,504),(255,510),(270,540),(273,546),(285,570),(306,612),(315,630),(322,644),(324,648),(325,650),(330,660),(350,700),(360,720),(378,756),(385,770),(390,780),(396,792),(399,798),(405,810),(414,828),(420,840),(434,868),(441,882),(450,900),(455,910),(462,924),(468,936),(486,972),(495,990),(504,1008),(506,1012),(510,1020)]
private theorem count62 : Block rows62 156852135039600 10345789422243 :=
  split (p:=2) (A:=rows22) (B:=rows61) (t:=51336) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count22 count61 (by decide +kernel)

def rows : Rows := rows62
def period : ℕ := 156852135039600
def hits : ℕ := 10345789422243
theorem exact_blocks : Block rows period hits := count62
end CatalogBlocks5
#print axioms CatalogBlocks5.exact_blocks
