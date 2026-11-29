import DivisorClassCounts

/-! Exact block count for the 3-square threshold. -/
namespace CatalogBlocks3
open DivisorClassCounts
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

private def rows0 : Rows := [(41,0)]
private theorem count0 : Block rows0 41 1 :=
  split (p:=41) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows1 : Rows := [(37,0),(41,0)]
private theorem count1 : Block rows1 1517 77 :=
  split (p:=37) (A:=rows0) (B:=[(1,0)]) (t:=1) (u:=41) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count0 DivisorClassCounts.all (by decide +kernel)

private def rows2 : Rows := [(407,0),(451,0)]
private theorem count2 : Block rows2 16687 77 :=
  split (p:=11) (A:=[]) (B:=rows1) (t:=1517) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count1 (by decide +kernel)

private def rows3 : Rows := [(31,0),(407,0),(451,0)]
private theorem count3 : Block rows3 517297 18997 :=
  split (p:=31) (A:=rows2) (B:=[(1,0)]) (t:=1) (u:=16687) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count2 DivisorClassCounts.all (by decide +kernel)

private def rows4 : Rows := [(403,0),(407,0),(451,0)]
private theorem count4 : Block rows4 6724861 47641 :=
  split (p:=13) (A:=rows2) (B:=rows3) (t:=31) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count2 count3 (by decide +kernel)

private def rows5 : Rows := [(23,0),(403,0),(407,0),(451,0)]
private theorem count5 : Block rows5 154671803 7772963 :=
  split (p:=23) (A:=rows4) (B:=[(1,0)]) (t:=1) (u:=6724861) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count4 DivisorClassCounts.all (by decide +kernel)

private def rows6 : Rows := [(391,0),(403,0),(407,0),(451,0)]
private theorem count6 : Block rows6 2629420651 25304851 :=
  split (p:=17) (A:=rows4) (B:=rows5) (t:=23) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count4 count5 (by decide +kernel)

private def rows7 : Rows := [(83,0),(391,0),(403,0),(407,0),(451,0)]
private theorem count7 : Block rows7 218241914033 4704418433 :=
  split (p:=83) (A:=rows6) (B:=[(1,0)]) (t:=1) (u:=2629420651) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count6 DivisorClassCounts.all (by decide +kernel)

private def rows8 : Rows := [(23,0)]
private theorem count8 : Block rows8 23 1 :=
  split (p:=23) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows9 : Rows := [(391,0)]
private theorem count9 : Block rows9 391 1 :=
  split (p:=17) (A:=[]) (B:=rows8) (t:=23) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count8 (by decide +kernel)

private def rows10 : Rows := [(83,0),(391,0)]
private theorem count10 : Block rows10 32453 473 :=
  split (p:=83) (A:=rows9) (B:=[(1,0)]) (t:=1) (u:=391) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count9 DivisorClassCounts.all (by decide +kernel)

private def rows11 : Rows := [(47,0),(83,0),(391,0)]
private theorem count11 : Block rows11 1525291 54211 :=
  split (p:=47) (A:=rows10) (B:=[(1,0)]) (t:=1) (u:=32453) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count10 DivisorClassCounts.all (by decide +kernel)

private def rows12 : Rows := [(13,0),(47,0),(83,0),(391,0)]
private theorem count12 : Block rows12 19828783 2175823 :=
  split (p:=13) (A:=rows11) (B:=[(1,0)]) (t:=1) (u:=1525291) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count11 DivisorClassCounts.all (by decide +kernel)

private def rows13 : Rows := [(11,0),(13,0),(47,0),(83,0),(391,0)]
private theorem count13 : Block rows13 218116613 41587013 :=
  split (p:=11) (A:=rows12) (B:=[(1,0)]) (t:=1) (u:=19828783) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count12 DivisorClassCounts.all (by decide +kernel)

private def rows14 : Rows := [(77,0),(83,0),(91,0),(329,0),(391,0),(403,0),(407,0),(451,0)]
private theorem count14 : Block rows14 71801589716857 3282358458457 :=
  split (p:=7) (A:=rows7) (B:=rows13) (t:=47) (u:=47027) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count7 count13 (by decide +kernel)

private def rows15 : Rows := [(59,0),(77,0),(83,0),(91,0),(329,0),(391,0),(403,0),(407,0),(451,0)]
private theorem count15 : Block rows15 4236293793294563 262178380307363 :=
  split (p:=59) (A:=rows14) (B:=[(1,0)]) (t:=1) (u:=71801589716857) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count14 DivisorClassCounts.all (by decide +kernel)

private def rows16 : Rows := [(59,0),(83,0),(391,0)]
private theorem count16 : Block rows16 1914727 59887 :=
  split (p:=59) (A:=rows10) (B:=[(1,0)]) (t:=1) (u:=32453) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count10 DivisorClassCounts.all (by decide +kernel)

private def rows17 : Rows := [(47,0),(59,0),(83,0),(391,0)]
private theorem count17 : Block rows17 89992169 4669529 :=
  split (p:=47) (A:=rows16) (B:=[(1,0)]) (t:=1) (u:=1914727) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 DivisorClassCounts.all (by decide +kernel)

private def rows18 : Rows := [(7,0),(47,0),(59,0),(83,0),(391,0)]
private theorem count18 : Block rows18 629945183 118009343 :=
  split (p:=7) (A:=rows17) (B:=[(1,0)]) (t:=1) (u:=89992169) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count17 DivisorClassCounts.all (by decide +kernel)

private def rows19 : Rows := [(49,0),(59,0),(83,0),(329,0),(391,0)]
private theorem count19 : Block rows19 4409616281 236226281 :=
  split (p:=7) (A:=rows16) (B:=rows18) (t:=329) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count16 count18 (by decide +kernel)

private def rows20 : Rows := [(37,0),(49,0),(59,0),(83,0),(329,0),(391,0)]
private theorem count20 : Block rows20 163155802397 12913762397 :=
  split (p:=37) (A:=rows19) (B:=[(1,0)]) (t:=1) (u:=4409616281) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count19 DivisorClassCounts.all (by decide +kernel)

private def rows21 : Rows := [(83,0)]
private theorem count21 : Block rows21 83 1 :=
  split (p:=83) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows22 : Rows := [(59,0),(83,0)]
private theorem count22 : Block rows22 4897 141 :=
  split (p:=59) (A:=rows21) (B:=[(1,0)]) (t:=1) (u:=83) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count21 DivisorClassCounts.all (by decide +kernel)

private def rows23 : Rows := [(37,0),(59,0),(83,0)]
private theorem count23 : Block rows23 181189 9973 :=
  split (p:=37) (A:=rows22) (B:=[(1,0)]) (t:=1) (u:=4897) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count22 DivisorClassCounts.all (by decide +kernel)

private def rows24 : Rows := [(17,0),(37,0),(59,0),(83,0)]
private theorem count24 : Block rows24 3080213 340757 :=
  split (p:=17) (A:=rows23) (B:=[(1,0)]) (t:=1) (u:=181189) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count23 DivisorClassCounts.all (by decide +kernel)

private def rows25 : Rows := [(7,0),(17,0),(37,0),(59,0),(83,0)]
private theorem count25 : Block rows25 21561491 5124755 :=
  split (p:=7) (A:=rows24) (B:=[(1,0)]) (t:=1) (u:=3080213) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count24 DivisorClassCounts.all (by decide +kernel)

private def rows26 : Rows := [(35,0),(37,0),(49,0),(59,0),(83,0),(85,0),(329,0),(391,0)]
private theorem count26 : Block rows26 815779011985 90434070673 :=
  split (p:=5) (A:=rows20) (B:=rows25) (t:=1) (u:=7567) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count20 count25 (by decide +kernel)

private def rows27 : Rows := [(31,0),(35,0),(37,0),(49,0),(59,0),(83,0),(85,0),(329,0),(391,0)]
private theorem count27 : Block rows27 25289149371535 3528801132175 :=
  split (p:=31) (A:=rows26) (B:=[(1,0)]) (t:=1) (u:=815779011985) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count26 DivisorClassCounts.all (by decide +kernel)

private def rows28 : Rows := [(19,0),(31,0),(35,0),(37,0),(49,0),(59,0),(83,0),(85,0),(329,0),(391,0)]
private theorem count28 : Block rows28 480493838059165 88807569750685 :=
  split (p:=19) (A:=rows27) (B:=[(1,0)]) (t:=1) (u:=25289149371535) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count27 DivisorClassCounts.all (by decide +kernel)

private def rows29 : Rows := [(13,0),(19,0),(31,0),(35,0),(37,0),(49,0),(59,0),(83,0),(85,0),(329,0),(391,0)]
private theorem count29 : Block rows29 6246419894769145 1546184675067385 :=
  split (p:=13) (A:=rows28) (B:=[(1,0)]) (t:=1) (u:=480493838059165) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count28 DivisorClassCounts.all (by decide +kernel)

private def rows30 : Rows := [(11,0),(13,0),(19,0),(31,0),(35,0),(37,0),(49,0),(59,0),(83,0),(85,0),(329,0),(391,0)]
private theorem count30 : Block rows30 68710618842460595 21708266645442995 :=
  split (p:=11) (A:=rows29) (B:=[(1,0)]) (t:=1) (u:=6246419894769145) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count29 DivisorClassCounts.all (by decide +kernel)

private def rows31 : Rows := [(55,0),(59,0),(65,0),(77,0),(83,0),(91,0),(95,0),(155,0),(175,0),(185,0),(245,0),(329,0),(391,0),(403,0),(407,0),(425,0),(451,0)]
private theorem count31 : Block rows31 14085676862704421975 1587433424080748375 :=
  split (p:=5) (A:=rows15) (B:=rows30) (t:=665) (u:=41) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count15 count30 (by decide +kernel)

private def rows32 : Rows := [(13,0),(41,0)]
private theorem count32 : Block rows32 533 53 :=
  split (p:=13) (A:=rows0) (B:=[(1,0)]) (t:=1) (u:=41) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count0 DivisorClassCounts.all (by decide +kernel)

private def rows33 : Rows := [(143,0),(451,0)]
private theorem count33 : Block rows33 5863 53 :=
  split (p:=11) (A:=[]) (B:=rows32) (t:=533) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count32 (by decide +kernel)

private def rows34 : Rows := [(83,0),(143,0),(451,0)]
private theorem count34 : Block rows34 486629 10209 :=
  split (p:=83) (A:=rows33) (B:=[(1,0)]) (t:=1) (u:=5863) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count33 DivisorClassCounts.all (by decide +kernel)

private def rows35 : Rows := [(47,0),(83,0)]
private theorem count35 : Block rows35 3901 129 :=
  split (p:=47) (A:=rows21) (B:=[(1,0)]) (t:=1) (u:=83) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count21 DivisorClassCounts.all (by decide +kernel)

private def rows36 : Rows := [(13,0),(47,0),(83,0)]
private theorem count36 : Block rows36 50713 5449 :=
  split (p:=13) (A:=rows35) (B:=[(1,0)]) (t:=1) (u:=3901) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count35 DivisorClassCounts.all (by decide +kernel)

private def rows37 : Rows := [(11,0),(13,0),(47,0),(83,0)]
private theorem count37 : Block rows37 557843 105203 :=
  split (p:=11) (A:=rows36) (B:=[(1,0)]) (t:=1) (u:=50713) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count36 DivisorClassCounts.all (by decide +kernel)

private def rows38 : Rows := [(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count38 : Block rows38 160100941 7192261 :=
  split (p:=7) (A:=rows34) (B:=rows37) (t:=47) (u:=41) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count34 count37 (by decide +kernel)

private def rows39 : Rows := [(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count39 : Block rows39 11367166811 663559211 :=
  split (p:=71) (A:=rows38) (B:=[(1,0)]) (t:=1) (u:=160100941) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count38 DivisorClassCounts.all (by decide +kernel)

private def rows40 : Rows := [(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count40 : Block rows40 761600176337 55162074737 :=
  split (p:=67) (A:=rows39) (B:=[(1,0)]) (t:=1) (u:=11367166811) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count39 DivisorClassCounts.all (by decide +kernel)

private def rows41 : Rows := [(59,0),(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count41 : Block rows41 44934410403883 3961000511083 :=
  split (p:=59) (A:=rows40) (B:=[(1,0)]) (t:=1) (u:=761600176337) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count40 DivisorClassCounts.all (by decide +kernel)

private def rows42 : Rows := [(37,0),(59,0),(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count42 : Block rows42 1662573184943671 187530428802871 :=
  split (p:=37) (A:=rows41) (B:=[(1,0)]) (t:=1) (u:=44934410403883) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count41 DivisorClassCounts.all (by decide +kernel)

private def rows43 : Rows := [(31,0),(37,0),(59,0),(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count43 : Block rows43 51539768733253801 7288486049029801 :=
  split (p:=31) (A:=rows42) (B:=[(1,0)]) (t:=1) (u:=1662573184943671) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count42 DivisorClassCounts.all (by decide +kernel)

private def rows44 : Rows := [(71,0),(83,0)]
private theorem count44 : Block rows44 5893 153 :=
  split (p:=71) (A:=rows21) (B:=[(1,0)]) (t:=1) (u:=83) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count21 DivisorClassCounts.all (by decide +kernel)

private def rows45 : Rows := [(67,0),(71,0),(83,0)]
private theorem count45 : Block rows45 394831 15991 :=
  split (p:=67) (A:=rows44) (B:=[(1,0)]) (t:=1) (u:=5893) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count44 DivisorClassCounts.all (by decide +kernel)

private def rows46 : Rows := [(59,0),(67,0),(71,0),(83,0)]
private theorem count46 : Block rows46 23295029 1322309 :=
  split (p:=59) (A:=rows45) (B:=[(1,0)]) (t:=1) (u:=394831) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count45 DivisorClassCounts.all (by decide +kernel)

private def rows47 : Rows := [(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count47 : Block rows47 861916073 70898153 :=
  split (p:=37) (A:=rows46) (B:=[(1,0)]) (t:=1) (u:=23295029) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count46 DivisorClassCounts.all (by decide +kernel)

private def rows48 : Rows := [(31,0),(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count48 : Block rows48 26719398263 2988860663 :=
  split (p:=31) (A:=rows47) (B:=[(1,0)]) (t:=1) (u:=861916073) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count47 DivisorClassCounts.all (by decide +kernel)

private def rows49 : Rows := [(13,0),(31,0),(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count49 : Block rows49 347352177419 62585726219 :=
  split (p:=13) (A:=rows48) (B:=[(1,0)]) (t:=1) (u:=26719398263) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count48 DivisorClassCounts.all (by decide +kernel)

private def rows50 : Rows := [(11,0),(13,0),(31,0),(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count50 : Block rows50 3820873951609 973209439609 :=
  split (p:=11) (A:=rows49) (B:=[(1,0)]) (t:=1) (u:=347352177419) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count49 DivisorClassCounts.all (by decide +kernel)

private def rows51 : Rows := [(7,0),(11,0),(13,0),(31,0),(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count51 : Block rows51 26746117661263 9660130589263 :=
  split (p:=7) (A:=rows50) (B:=[(1,0)]) (t:=1) (u:=3820873951609) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count50 DivisorClassCounts.all (by decide +kernel)

private def rows52 : Rows := [(5,0),(7,0),(11,0),(13,0),(31,0),(37,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count52 : Block rows52 133730588306315 65386640018315 :=
  split (p:=5) (A:=rows51) (B:=[(1,0)]) (t:=1) (u:=26746117661263) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count51 DivisorClassCounts.all (by decide +kernel)

private def rows53 : Rows := [(25,0),(31,0),(35,0),(37,0),(55,0),(59,0),(65,0),(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count53 : Block rows53 1288494218331345025 271769776295889025 :=
  split (p:=5) (A:=rows43) (B:=rows52) (t:=5) (u:=1927) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count43 count52 (by decide +kernel)

private def rows54 : Rows := [(23,0),(25,0),(31,0),(35,0),(37,0),(55,0),(59,0),(65,0),(67,0),(71,0),(77,0),(83,0),(91,0),(143,0),(329,0),(451,0)]
private theorem count54 : Block rows54 29635367021620935575 7267429296840903575 :=
  split (p:=23) (A:=rows53) (B:=[(1,0)]) (t:=1) (u:=1288494218331345025) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count53 DivisorClassCounts.all (by decide +kernel)

private def rows55 : Rows := [(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count55 : Block rows55 955096189 76187389 :=
  split (p:=41) (A:=rows46) (B:=[(1,0)]) (t:=1) (u:=23295029) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count46 DivisorClassCounts.all (by decide +kernel)

private def rows56 : Rows := [(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count56 : Block rows56 35338558993 3697842193 :=
  split (p:=37) (A:=rows55) (B:=[(1,0)]) (t:=1) (u:=955096189) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count55 DivisorClassCounts.all (by decide +kernel)

private def rows57 : Rows := [(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count57 : Block rows57 1095495328783 146273824783 :=
  split (p:=31) (A:=rows56) (B:=[(1,0)]) (t:=1) (u:=35338558993) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count56 DivisorClassCounts.all (by decide +kernel)

private def rows58 : Rows := [(13,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count58 : Block rows58 14241439274179 2850781226179 :=
  split (p:=13) (A:=rows57) (B:=[(1,0)]) (t:=1) (u:=1095495328783) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count57 DivisorClassCounts.all (by decide +kernel)

private def rows59 : Rows := [(5,0),(13,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count59 : Block rows59 71207196370895 25644564178895 :=
  split (p:=5) (A:=rows58) (B:=[(1,0)]) (t:=1) (u:=14241439274179) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count58 DivisorClassCounts.all (by decide +kernel)

private def rows60 : Rows := [(25,0),(31,0),(37,0),(41,0),(59,0),(65,0),(67,0),(71,0),(83,0)]
private theorem count60 : Block rows60 356035981854475 63675758622475 :=
  split (p:=5) (A:=rows57) (B:=rows59) (t:=65) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count57 count59 (by decide +kernel)

private def rows61 : Rows := [(23,0),(25,0),(31,0),(37,0),(41,0),(59,0),(65,0),(67,0),(71,0),(83,0)]
private theorem count61 : Block rows61 8188827582652925 1756902671548925 :=
  split (p:=23) (A:=rows60) (B:=[(1,0)]) (t:=1) (u:=356035981854475) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count60 DivisorClassCounts.all (by decide +kernel)

private def rows62 : Rows := [(11,0),(23,0),(25,0),(31,0),(37,0),(41,0),(59,0),(65,0),(67,0),(71,0),(83,0)]
private theorem count62 : Block rows62 90077103409182175 25757854298142175 :=
  split (p:=11) (A:=rows61) (B:=[(1,0)]) (t:=1) (u:=8188827582652925) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count61 DivisorClassCounts.all (by decide +kernel)

private def rows63 : Rows := [(23,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count63 : Block rows63 25196392562009 4313519474009 :=
  split (p:=23) (A:=rows57) (B:=[(1,0)]) (t:=1) (u:=1095495328783) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count57 DivisorClassCounts.all (by decide +kernel)

private def rows64 : Rows := [(13,0),(23,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count64 : Block rows64 327553103306117 76958626250117 :=
  split (p:=13) (A:=rows63) (B:=[(1,0)]) (t:=1) (u:=25196392562009) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count63 DivisorClassCounts.all (by decide +kernel)

private def rows65 : Rows := [(11,0),(13,0),(23,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count65 : Block rows65 3603084136367287 1097139365807287 :=
  split (p:=11) (A:=rows64) (B:=[(1,0)]) (t:=1) (u:=327553103306117) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count64 DivisorClassCounts.all (by decide +kernel)

private def rows66 : Rows := [(5,0),(11,0),(13,0),(23,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count66 : Block rows66 18015420681836435 7991641599596435 :=
  split (p:=5) (A:=rows65) (B:=[(1,0)]) (t:=1) (u:=3603084136367287) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count65 DivisorClassCounts.all (by decide +kernel)

private def rows67 : Rows := [(3,0),(5,0),(11,0),(13,0),(23,0),(31,0),(37,0),(41,0),(59,0),(67,0),(71,0),(83,0)]
private theorem count67 : Block rows67 54046262045509305 33998703881029305 :=
  split (p:=3) (A:=rows66) (B:=[(1,0)]) (t:=1) (u:=18015420681836435) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count66 DivisorClassCounts.all (by decide +kernel)

private def rows68 : Rows := [(9,0),(11,0),(15,0),(23,0),(25,0),(31,0),(37,0),(39,0),(41,0),(59,0),(65,0),(67,0),(71,0),(83,0)]
private theorem count68 : Block rows68 810693930682639575 324540645193999575 :=
  split (p:=3) (A:=rows62) (B:=rows67) (t:=3) (u:=5) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count62 count67 (by decide +kernel)

private def rows69 : Rows := [(7,0),(9,0),(11,0),(15,0),(23,0),(25,0),(31,0),(37,0),(39,0),(41,0),(59,0),(65,0),(67,0),(71,0),(83,0)]
private theorem count69 : Block rows69 5674857514778477025 2757937801846637025 :=
  split (p:=7) (A:=rows68) (B:=[(1,0)]) (t:=1) (u:=810693930682639575) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count68 DivisorClassCounts.all (by decide +kernel)

private def rows70 : Rows := [(21,0),(23,0),(25,0),(27,0),(31,0),(33,0),(35,0),(37,0),(45,0),(55,0),(59,0),(65,0),(67,0),(71,0),(77,0),(83,0),(91,0),(117,0),(123,0),(143,0),(329,0),(451,0)]
private theorem count70 : Block rows70 800154909583765260525 260436804029928204525 :=
  split (p:=3) (A:=rows54) (B:=rows69) (t:=9) (u:=47) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count54 count69 (by decide +kernel)

private def rows71 : Rows := [(19,0),(21,0),(23,0),(25,0),(27,0),(31,0),(33,0),(35,0),(37,0),(45,0),(55,0),(59,0),(65,0),(67,0),(71,0),(77,0),(83,0),(91,0),(117,0),(123,0),(143,0),(329,0),(451,0)]
private theorem count71 : Block rows71 15202943282091539949975 5488017382122472941975 :=
  split (p:=19) (A:=rows70) (B:=[(1,0)]) (t:=1) (u:=800154909583765260525) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count70 DivisorClassCounts.all (by decide +kernel)

private def rows72 : Rows := [(17,0),(19,0),(21,0),(23,0),(25,0),(27,0),(31,0),(33,0),(35,0),(37,0),(45,0),(55,0),(59,0),(65,0),(67,0),(71,0),(77,0),(83,0),(91,0),(117,0),(123,0),(143,0),(329,0),(451,0)]
private theorem count72 : Block rows72 258450035795556179149575 103011221396051107021575 :=
  split (p:=17) (A:=rows71) (B:=[(1,0)]) (t:=1) (u:=15202943282091539949975) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count71 DivisorClassCounts.all (by decide +kernel)

private def rows73 : Rows := [(51,0),(55,0),(57,0),(59,0),(63,0),(65,0),(69,0),(75,0),(77,0),(81,0),(83,0),(91,0),(93,0),(95,0),(99,0),(105,0),(111,0),(135,0),(155,0),(175,0),(185,0),(201,0),(213,0),(245,0),(329,0),(351,0),(369,0),(391,0),(403,0),(407,0),(425,0),(429,0),(451,0)]
private theorem count73 : Block rows73 5427450751706679762141075 1128855272883372230224275 :=
  split (p:=3) (A:=rows31) (B:=rows72) (t:=128439) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count31 count72 (by decide +kernel)

private def rows74 : Rows := [(19,0)]
private theorem count74 : Block rows74 19 1 :=
  split (p:=19) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows75 : Rows := [(17,0),(19,0)]
private theorem count75 : Block rows75 323 35 :=
  split (p:=17) (A:=rows74) (B:=[(1,0)]) (t:=1) (u:=19) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count74 DivisorClassCounts.all (by decide +kernel)

private def rows76 : Rows := [(221,0),(247,0)]
private theorem count76 : Block rows76 4199 35 :=
  split (p:=13) (A:=[]) (B:=rows75) (t:=323) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count75 (by decide +kernel)

private def rows77 : Rows := [(13,0),(17,0),(19,0)]
private theorem count77 : Block rows77 4199 743 :=
  split (p:=13) (A:=rows75) (B:=[(1,0)]) (t:=1) (u:=323) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count75 DivisorClassCounts.all (by decide +kernel)

private def rows78 : Rows := [(143,0),(187,0),(209,0),(221,0),(247,0)]
private theorem count78 : Block rows78 46189 1093 :=
  split (p:=11) (A:=rows76) (B:=rows77) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count76 count77 (by decide +kernel)

private def rows79 : Rows := [(127,0),(143,0),(187,0),(209,0),(221,0),(247,0)]
private theorem count79 : Block rows79 5866003 183907 :=
  split (p:=127) (A:=rows78) (B:=[(1,0)]) (t:=1) (u:=46189) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count78 DivisorClassCounts.all (by decide +kernel)

private def rows80 : Rows := [(127,0)]
private theorem count80 : Block rows80 127 1 :=
  split (p:=127) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows81 : Rows := [(29,0),(127,0)]
private theorem count81 : Block rows81 3683 155 :=
  split (p:=29) (A:=rows80) (B:=[(1,0)]) (t:=1) (u:=127) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count80 DivisorClassCounts.all (by decide +kernel)

private def rows82 : Rows := [(19,0),(29,0),(127,0)]
private theorem count82 : Block rows82 69977 6473 :=
  split (p:=19) (A:=rows81) (B:=[(1,0)]) (t:=1) (u:=3683) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count81 DivisorClassCounts.all (by decide +kernel)

private def rows83 : Rows := [(17,0),(19,0),(29,0),(127,0)]
private theorem count83 : Block rows83 1189609 173545 :=
  split (p:=17) (A:=rows82) (B:=[(1,0)]) (t:=1) (u:=69977) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count82 DivisorClassCounts.all (by decide +kernel)

private def rows84 : Rows := [(13,0),(17,0),(19,0),(29,0),(127,0)]
private theorem count84 : Block rows84 15464917 3272149 :=
  split (p:=13) (A:=rows83) (B:=[(1,0)]) (t:=1) (u:=1189609) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count83 DivisorClassCounts.all (by decide +kernel)

private def rows85 : Rows := [(11,0),(13,0),(17,0),(19,0),(29,0),(127,0)]
private theorem count85 : Block rows85 170114087 48186407 :=
  split (p:=11) (A:=rows84) (B:=[(1,0)]) (t:=1) (u:=15464917) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count84 DivisorClassCounts.all (by decide +kernel)

private def rows86 : Rows := [(77,0),(91,0),(119,0),(127,0),(133,0),(143,0),(187,0),(203,0),(209,0),(221,0),(247,0)]
private theorem count86 : Block rows86 1190798609 80186225 :=
  split (p:=7) (A:=rows79) (B:=rows85) (t:=29) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count79 count85 (by decide +kernel)

private def rows87 : Rows := [(37,0),(77,0),(91,0),(119,0),(127,0),(133,0),(143,0),(187,0),(203,0),(209,0),(221,0),(247,0)]
private theorem count87 : Block rows87 44059548533 4077502709 :=
  split (p:=37) (A:=rows86) (B:=[(1,0)]) (t:=1) (u:=1190798609) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count86 DivisorClassCounts.all (by decide +kernel)

private def rows88 : Rows := [(31,0),(37,0),(77,0),(91,0),(119,0),(127,0),(133,0),(143,0),(187,0),(203,0),(209,0),(221,0),(247,0)]
private theorem count88 : Block rows88 1365846004523 166384629803 :=
  split (p:=31) (A:=rows87) (B:=[(1,0)]) (t:=1) (u:=44059548533) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count87 DivisorClassCounts.all (by decide +kernel)

private def rows89 : Rows := [(13,0)]
private theorem count89 : Block rows89 13 1 :=
  split (p:=13) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows90 : Rows := [(143,0)]
private theorem count90 : Block rows90 143 1 :=
  split (p:=11) (A:=[]) (B:=rows89) (t:=13) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count89 (by decide +kernel)

private def rows91 : Rows := [(127,0),(143,0)]
private theorem count91 : Block rows91 18161 269 :=
  split (p:=127) (A:=rows90) (B:=[(1,0)]) (t:=1) (u:=143) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count90 DivisorClassCounts.all (by decide +kernel)

private def rows92 : Rows := [(41,0),(127,0),(143,0)]
private theorem count92 : Block rows92 744601 28921 :=
  split (p:=41) (A:=rows91) (B:=[(1,0)]) (t:=1) (u:=18161) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count91 DivisorClassCounts.all (by decide +kernel)

private def rows93 : Rows := [(37,0),(41,0),(127,0),(143,0)]
private theorem count93 : Block rows93 27550237 1785757 :=
  split (p:=37) (A:=rows92) (B:=[(1,0)]) (t:=1) (u:=744601) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count92 DivisorClassCounts.all (by decide +kernel)

private def rows94 : Rows := [(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count94 : Block rows94 854057347 81122947 :=
  split (p:=31) (A:=rows93) (B:=[(1,0)]) (t:=1) (u:=27550237) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count93 DivisorClassCounts.all (by decide +kernel)

private def rows95 : Rows := [(29,0),(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count95 : Block rows95 24767663063 3125499863 :=
  split (p:=29) (A:=rows94) (B:=[(1,0)]) (t:=1) (u:=854057347) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count94 DivisorClassCounts.all (by decide +kernel)

private def rows96 : Rows := [(19,0),(29,0),(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count96 : Block rows96 470585598197 81026660597 :=
  split (p:=19) (A:=rows95) (B:=[(1,0)]) (t:=1) (u:=24767663063) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count95 DivisorClassCounts.all (by decide +kernel)

private def rows97 : Rows := [(17,0),(19,0),(29,0),(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count97 : Block rows97 7999955169349 1767012167749 :=
  split (p:=17) (A:=rows96) (B:=[(1,0)]) (t:=1) (u:=470585598197) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count96 DivisorClassCounts.all (by decide +kernel)

private def rows98 : Rows := [(7,0),(17,0),(19,0),(29,0),(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count98 : Block rows98 55999686185443 18602028175843 :=
  split (p:=7) (A:=rows97) (B:=[(1,0)]) (t:=1) (u:=7999955169349) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count97 DivisorClassCounts.all (by decide +kernel)

private def rows99 : Rows := [(5,0),(7,0),(17,0),(19,0),(29,0),(31,0),(37,0),(41,0),(127,0),(143,0)]
private theorem count99 : Block rows99 279998430927215 130407798888815 :=
  split (p:=5) (A:=rows98) (B:=[(1,0)]) (t:=1) (u:=55999686185443) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count98 DivisorClassCounts.all (by decide +kernel)

private def rows100 : Rows := [(25,0),(31,0),(35,0),(37,0),(77,0),(85,0),(91,0),(95,0),(119,0),(127,0),(133,0),(143,0),(145,0),(187,0),(203,0),(205,0),(209,0),(221,0),(247,0)]
private theorem count100 : Block rows100 1399992154636075 266843195327275 :=
  split (p:=5) (A:=rows88) (B:=rows99) (t:=205) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count88 count99 (by decide +kernel)

private def rows101 : Rows := [(23,0),(25,0),(31,0),(35,0),(37,0),(77,0),(85,0),(91,0),(95,0),(119,0),(127,0),(133,0),(143,0),(145,0),(187,0),(203,0),(205,0),(209,0),(221,0),(247,0)]
private theorem count101 : Block rows101 32199819556629725 7270542451836125 :=
  split (p:=23) (A:=rows100) (B:=[(1,0)]) (t:=1) (u:=1399992154636075) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count100 DivisorClassCounts.all (by decide +kernel)

private def rows102 : Rows := [(73,0),(127,0)]
private theorem count102 : Block rows102 9271 199 :=
  split (p:=73) (A:=rows80) (B:=[(1,0)]) (t:=1) (u:=127) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count80 DivisorClassCounts.all (by decide +kernel)

private def rows103 : Rows := [(67,0),(73,0),(127,0)]
private theorem count103 : Block rows103 621157 22405 :=
  split (p:=67) (A:=rows102) (B:=[(1,0)]) (t:=1) (u:=9271) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count102 DivisorClassCounts.all (by decide +kernel)

private def rows104 : Rows := [(59,0),(67,0),(73,0),(127,0)]
private theorem count104 : Block rows104 36648263 1920647 :=
  split (p:=59) (A:=rows103) (B:=[(1,0)]) (t:=1) (u:=621157) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count103 DivisorClassCounts.all (by decide +kernel)

private def rows105 : Rows := [(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count105 : Block rows105 1722468361 124998025 :=
  split (p:=47) (A:=rows104) (B:=[(1,0)]) (t:=1) (u:=36648263) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count104 DivisorClassCounts.all (by decide +kernel)

private def rows106 : Rows := [(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count106 : Block rows106 63731329357 6222397261 :=
  split (p:=37) (A:=rows105) (B:=[(1,0)]) (t:=1) (u:=1722468361) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count105 DivisorClassCounts.all (by decide +kernel)

private def rows107 : Rows := [(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count107 : Block rows107 1975671210067 250403247187 :=
  split (p:=31) (A:=rows106) (B:=[(1,0)]) (t:=1) (u:=63731329357) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count106 DivisorClassCounts.all (by decide +kernel)

private def rows108 : Rows := [(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count108 : Block rows108 57294465091943 8986962131303 :=
  split (p:=29) (A:=rows107) (B:=[(1,0)]) (t:=1) (u:=1975671210067) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count107 DivisorClassCounts.all (by decide +kernel)

private def rows109 : Rows := [(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count109 : Block rows109 1317772697114689 255007631980609 :=
  split (p:=23) (A:=rows108) (B:=[(1,0)]) (t:=1) (u:=57294465091943) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count108 DivisorClassCounts.all (by decide +kernel)

private def rows110 : Rows := [(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count110 : Block rows110 25037681245179091 5907910072765651 :=
  split (p:=19) (A:=rows109) (B:=[(1,0)]) (t:=1) (u:=1317772697114689) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count109 DivisorClassCounts.all (by decide +kernel)

private def rows111 : Rows := [(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count111 : Block rows111 425640581168044547 119564242409429507 :=
  split (p:=17) (A:=rows110) (B:=[(1,0)]) (t:=1) (u:=25037681245179091) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count110 DivisorClassCounts.all (by decide +kernel)

private def rows112 : Rows := [(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count112 : Block rows112 5533327555184579111 1860411490081198631 :=
  split (p:=13) (A:=rows111) (B:=[(1,0)]) (t:=1) (u:=425640581168044547) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count111 DivisorClassCounts.all (by decide +kernel)

private def rows113 : Rows := [(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count113 : Block rows113 60866603107030370221 24137442455996565421 :=
  split (p:=11) (A:=rows112) (B:=[(1,0)]) (t:=1) (u:=5533327555184579111) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count112 DivisorClassCounts.all (by decide +kernel)

private def rows114 : Rows := [(3,0),(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count114 : Block rows114 182599809321091110663 109141488019023501063 :=
  split (p:=3) (A:=rows113) (B:=[(1,0)]) (t:=1) (u:=60866603107030370221) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count113 DivisorClassCounts.all (by decide +kernel)

private def rows115 : Rows := [(9,0),(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count115 : Block rows115 547799427963273331989 253966142755002893589 :=
  split (p:=3) (A:=rows113) (B:=rows114) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count113 count114 (by decide +kernel)

private def rows116 : Rows := [(7,0),(9,0),(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count116 : Block rows116 3834595995742913323923 2071596284493290693523 :=
  split (p:=7) (A:=rows115) (B:=[(1,0)]) (t:=1) (u:=547799427963273331989) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count115 DivisorClassCounts.all (by decide +kernel)

private def rows117 : Rows := [(5,0),(7,0),(9,0),(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(47,0),(59,0),(67,0),(73,0),(127,0)]
private theorem count117 : Block rows117 19172979978714566619615 12120981133716076098015 :=
  split (p:=5) (A:=rows116) (B:=[(1,0)]) (t:=1) (u:=3834595995742913323923) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count116 DivisorClassCounts.all (by decide +kernel)

private def rows118 : Rows := [(15,0),(21,0),(23,0),(25,0),(27,0),(31,0),(33,0),(35,0),(37,0),(39,0),(51,0),(57,0),(77,0),(85,0),(87,0),(91,0),(95,0),(119,0),(127,0),(133,0),(141,0),(143,0),(145,0),(177,0),(187,0),(201,0),(203,0),(205,0),(209,0),(219,0),(221,0),(247,0)]
private theorem count118 : Block rows118 11791382686909458471063225 4259754109818973946928825 :=
  split (p:=3) (A:=rows101) (B:=rows117) (t:=122064687) (u:=205) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count101 count117 (by decide +kernel)

private def rows119 : Rows := [(17,0)]
private theorem count119 : Block rows119 17 1 :=
  split (p:=17) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows120 : Rows := [(11,0),(17,0)]
private theorem count120 : Block rows120 187 27 :=
  split (p:=11) (A:=rows119) (B:=[(1,0)]) (t:=1) (u:=17) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count119 DivisorClassCounts.all (by decide +kernel)

private def rows121 : Rows := [(7,0),(11,0),(17,0)]
private theorem count121 : Block rows121 1309 349 :=
  split (p:=7) (A:=rows120) (B:=[(1,0)]) (t:=1) (u:=187) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count120 DivisorClassCounts.all (by decide +kernel)

private def rows122 : Rows := [(49,0),(77,0),(119,0)]
private theorem count122 : Block rows122 9163 349 :=
  split (p:=7) (A:=[]) (B:=rows121) (t:=1309) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count121 (by decide +kernel)

private def rows123 : Rows := [(5,0)]
private theorem count123 : Block rows123 5 1 :=
  split (p:=5) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows124 : Rows := [(25,0)]
private theorem count124 : Block rows124 25 1 :=
  split (p:=5) (A:=[]) (B:=rows123) (t:=5) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count123 (by decide +kernel)

private def rows125 : Rows := [(19,0),(25,0)]
private theorem count125 : Block rows125 475 43 :=
  split (p:=19) (A:=rows124) (B:=[(1,0)]) (t:=1) (u:=25) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count124 DivisorClassCounts.all (by decide +kernel)

private def rows126 : Rows := [(17,0),(19,0),(25,0)]
private theorem count126 : Block rows126 8075 1163 :=
  split (p:=17) (A:=rows125) (B:=[(1,0)]) (t:=1) (u:=475) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count125 DivisorClassCounts.all (by decide +kernel)

private def rows127 : Rows := [(11,0),(17,0),(19,0),(25,0)]
private theorem count127 : Block rows127 88825 19705 :=
  split (p:=11) (A:=rows126) (B:=[(1,0)]) (t:=1) (u:=8075) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count126 DivisorClassCounts.all (by decide +kernel)

private def rows128 : Rows := [(7,0),(11,0),(17,0),(19,0),(25,0)]
private theorem count128 : Block rows128 621775 207055 :=
  split (p:=7) (A:=rows127) (B:=[(1,0)]) (t:=1) (u:=88825) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count127 DivisorClassCounts.all (by decide +kernel)

private def rows129 : Rows := [(35,0),(49,0),(55,0),(77,0),(85,0),(95,0),(119,0),(125,0)]
private theorem count129 : Block rows129 21762125 2112485 :=
  split (p:=5) (A:=rows122) (B:=rows128) (t:=475) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count122 count128 (by decide +kernel)

private def rows130 : Rows := [(13,0),(35,0),(49,0),(55,0),(77,0),(85,0),(95,0),(119,0),(125,0)]
private theorem count130 : Block rows130 282907625 47111945 :=
  split (p:=13) (A:=rows129) (B:=[(1,0)]) (t:=1) (u:=21762125) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count129 DivisorClassCounts.all (by decide +kernel)

private def rows131 : Rows := [(31,0)]
private theorem count131 : Block rows131 31 1 :=
  split (p:=31) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows132 : Rows := [(19,0),(31,0)]
private theorem count132 : Block rows132 589 49 :=
  split (p:=19) (A:=rows131) (B:=[(1,0)]) (t:=1) (u:=31) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count131 DivisorClassCounts.all (by decide +kernel)

private def rows133 : Rows := [(17,0),(19,0),(31,0)]
private theorem count133 : Block rows133 10013 1373 :=
  split (p:=17) (A:=rows132) (B:=[(1,0)]) (t:=1) (u:=589) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count132 DivisorClassCounts.all (by decide +kernel)

private def rows134 : Rows := [(13,0),(17,0),(19,0),(31,0)]
private theorem count134 : Block rows134 130169 26489 :=
  split (p:=13) (A:=rows133) (B:=[(1,0)]) (t:=1) (u:=10013) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count133 DivisorClassCounts.all (by decide +kernel)

private def rows135 : Rows := [(11,0),(13,0),(17,0),(19,0),(31,0)]
private theorem count135 : Block rows135 1431859 395059 :=
  split (p:=11) (A:=rows134) (B:=[(1,0)]) (t:=1) (u:=130169) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count134 DivisorClassCounts.all (by decide +kernel)

private def rows136 : Rows := [(7,0),(11,0),(13,0),(17,0),(19,0),(31,0)]
private theorem count136 : Block rows136 10023013 3802213 :=
  split (p:=7) (A:=rows135) (B:=[(1,0)]) (t:=1) (u:=1431859) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count135 DivisorClassCounts.all (by decide +kernel)

private def rows137 : Rows := [(5,0),(7,0),(11,0),(13,0),(17,0),(19,0),(31,0)]
private theorem count137 : Block rows137 50115065 25231865 :=
  split (p:=5) (A:=rows136) (B:=[(1,0)]) (t:=1) (u:=10023013) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count136 DivisorClassCounts.all (by decide +kernel)

private def rows138 : Rows := [(3,0),(5,0),(7,0),(11,0),(13,0),(17,0),(19,0),(31,0)]
private theorem count138 : Block rows138 150345195 100578795 :=
  split (p:=3) (A:=rows137) (B:=[(1,0)]) (t:=1) (u:=50115065) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count137 DivisorClassCounts.all (by decide +kernel)

private def rows139 : Rows := [(9,0),(13,0),(15,0),(21,0),(33,0),(35,0),(49,0),(51,0),(55,0),(57,0),(77,0),(85,0),(93,0),(95,0),(119,0),(125,0)]
private theorem count139 : Block rows139 78931227375 26364110895 :=
  split (p:=3) (A:=rows130) (B:=rows138) (t:=93) (u:=175) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count130 count138 (by decide +kernel)

private def rows140 : Rows := [(29,0)]
private theorem count140 : Block rows140 29 1 :=
  split (p:=29) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows141 : Rows := [(7,0),(29,0)]
private theorem count141 : Block rows141 203 35 :=
  split (p:=7) (A:=rows140) (B:=[(1,0)]) (t:=1) (u:=29) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count140 DivisorClassCounts.all (by decide +kernel)

private def rows142 : Rows := [(3,0),(7,0),(29,0)]
private theorem count142 : Block rows142 609 273 :=
  split (p:=3) (A:=rows141) (B:=[(1,0)]) (t:=1) (u:=203) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count141 DivisorClassCounts.all (by decide +kernel)

private def rows143 : Rows := [(7,0)]
private theorem count143 : Block rows143 7 1 :=
  split (p:=7) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows144 : Rows := [(5,0),(7,0)]
private theorem count144 : Block rows144 35 11 :=
  split (p:=5) (A:=rows143) (B:=[(1,0)]) (t:=1) (u:=7) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count143 DivisorClassCounts.all (by decide +kernel)

private def rows145 : Rows := [(3,0),(5,0),(7,0)]
private theorem count145 : Block rows145 105 57 :=
  split (p:=3) (A:=rows144) (B:=[(1,0)]) (t:=1) (u:=35) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count144 DivisorClassCounts.all (by decide +kernel)

private def rows146 : Rows := [(9,0),(15,0),(21,0)]
private theorem count146 : Block rows146 315 57 :=
  split (p:=3) (A:=[]) (B:=rows145) (t:=105) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count145 (by decide +kernel)

private def rows147 : Rows := [(3,0)]
private theorem count147 : Block rows147 3 1 :=
  split (p:=3) (A:=[]) (B:=[(1,0)]) (t:=1) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none DivisorClassCounts.all (by decide +kernel)

private def rows148 : Rows := [(9,0)]
private theorem count148 : Block rows148 9 1 :=
  split (p:=3) (A:=[]) (B:=rows147) (t:=3) (u:=1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) DivisorClassCounts.none count147 (by decide +kernel)

private def rows149 : Rows := [(9,18)]
private theorem count149 : Block rows149 18 1 :=
  split (p:=2) (A:=rows148) (B:=[]) (t:=1) (u:=9) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count148 DivisorClassCounts.none (by decide +kernel)

private def rows150 : Rows := [(9,18),(15,30),(18,36),(21,42)]
private theorem count150 : Block rows150 1260 149 :=
  split (p:=2) (A:=rows146) (B:=rows149) (t:=2) (u:=35) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count146 count149 (by decide +kernel)

private def rows151 : Rows := [(3,6),(7,14),(9,18),(15,30),(18,36),(21,42),(29,58),(30,60),(35,70),(36,72),(39,78),(42,84),(45,90),(57,114),(63,126)]
private theorem count151 : Block rows151 73080 20701 :=
  split (p:=2) (A:=rows142) (B:=rows150) (t:=60) (u:=29) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count142 count150 (by decide +kernel)

private def rows152 : Rows := [(6,12),(9,18),(13,26),(14,28),(15,30),(18,36),(21,42),(27,54),(30,60),(33,66),(35,70),(36,72),(42,84),(45,90),(49,98),(51,102),(55,110),(57,114),(58,116),(60,120),(63,126),(65,130),(70,140),(72,144),(77,154),(78,156),(81,162),(84,168),(85,170),(90,180),(91,182),(93,186),(95,190),(99,198),(105,210),(114,228),(117,234),(119,238),(125,250),(126,252)]
private theorem count152 : Block rows152 36624089502000 11303633530465 :=
  split (p:=2) (A:=rows139) (B:=rows151) (t:=232) (u:=250575325) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count139 count151 (by decide +kernel)

private def rows153 : Rows := [(12,24),(15,30),(18,36),(21,42),(23,46),(25,50),(26,52),(27,54),(28,56),(30,60),(31,62),(33,66),(35,70),(36,72),(37,74),(39,78),(42,84),(45,90),(51,102),(54,108),(57,114),(60,120),(63,126),(66,132),(70,140),(72,144),(75,150),(77,154),(84,168),(85,170),(87,174),(90,180),(91,182),(95,190),(98,196),(102,204),(105,210),(110,220),(111,222),(114,228),(116,232),(117,234),(119,238),(120,240),(126,252),(127,254),(130,260),(133,266),(135,270),(140,280),(141,282),(143,286),(144,288),(145,290),(153,306),(154,308),(156,312),(161,322),(162,324),(165,330),(168,336),(170,340),(175,350),(177,354),(180,360),(182,364),(185,370),(186,372),(187,374),(189,378),(190,380),(195,390),(198,396),(201,402),(203,406),(205,410),(207,414),(209,418),(210,420),(217,434),(219,438),(221,442),(225,450),(228,456),(231,462),(234,468),(238,476),(243,486),(247,494),(250,500),(252,504),(253,506),(255,510)]
private theorem count153 : Block rows153 13206348609338593487590812000 4423461429741493428333425145 :=
  split (p:=2) (A:=rows118) (B:=rows152) (t:=560) (u:=180295930750953) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count118 count152 (by decide +kernel)

private def rows154 : Rows := [(24,48),(30,60),(36,72),(42,84),(46,92),(50,100),(51,102),(52,104),(54,108),(55,110),(56,112),(57,114),(59,118),(60,120),(62,124),(63,126),(65,130),(66,132),(69,138),(70,140),(72,144),(74,148),(75,150),(77,154),(78,156),(81,162),(83,166),(84,168),(90,180),(91,182),(93,186),(95,190),(99,198),(102,204),(105,210),(108,216),(111,222),(114,228),(120,240),(126,252),(132,264),(135,270),(140,280),(144,288),(150,300),(154,308),(155,310),(165,330),(168,336),(170,340),(171,342),(174,348),(175,350),(180,360),(182,364),(185,370),(189,378),(190,380),(195,390),(196,392),(201,402),(204,408),(210,420),(213,426),(220,440),(222,444),(225,450),(228,456),(231,462),(232,464),(234,468),(238,476),(240,480),(245,490),(252,504),(254,508),(255,510),(260,520),(266,532),(270,540),(273,546),(275,550),(280,560),(282,564),(285,570),(286,572),(288,576),(290,580),(297,594),(306,612),(308,616),(312,624),(315,630),(322,644),(324,648),(325,650),(329,658),(330,660),(336,672),(340,680),(345,690),(350,700),(351,702),(354,708),(360,720),(364,728),(369,738),(370,740),(372,744),(374,748),(378,756),(380,760),(385,770),(390,780),(391,782),(396,792),(399,798),(402,804),(403,806),(405,810),(406,812),(407,814),(410,820),(414,828),(418,836),(420,840),(425,850),(429,858),(434,868),(438,876),(441,882),(442,884),(450,900),(451,902),(455,910),(456,912),(462,924),(468,936),(475,950),(476,952),(483,966),(486,972),(494,988),(495,990),(500,1000),(504,1008),(506,1012),(510,1020)]
private theorem count154 : Block rows154 466950074128993988534235930696000 126762838586343954230845559494455 :=
  split (p:=2) (A:=rows73) (B:=rows153) (t:=43017440) (u:=17679) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) count73 count153 (by decide +kernel)

def rows : Rows := rows154
def period : ℕ := 1400850222386981965602707792088000
def hits : ℕ := 380288515759031862692536678483365
theorem exact_blocks : Block rows period hits := by
  intro j
  have aligned := count154 (j*3)
  rw [Nat.mul_assoc,Nat.mul_assoc] at aligned
  exact aligned
end CatalogBlocks3
#print axioms CatalogBlocks3.exact_blocks
