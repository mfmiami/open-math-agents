import AxisCollisionCertificates
import FiniteAxisPrimes

/-! Seed exponents with certified repeated-prime obstructions. -/
namespace FiniteAxisTable
open AxisCollisionCertificates FiniteAxisPrimes

private def r2_30 : Entry := (30,[13,7,41,7])
private theorem r2_30_ok : Valid 2 r2_30 :=
  entry 2 30 _ (by decide) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_31 : Entry := (31,[3,715827883,59,3])
private theorem r2_31_ok : Valid 2 r2_31 :=
  entry 2 31 _ (by decide) ⟨prime3,⟨prime715827883,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_37 : Entry := (37,[1777,7,25781083,7])
private theorem r2_37_ok : Valid 2 r2_37 :=
  entry 2 37 _ (by decide) ⟨prime1777,⟨prime7,⟨prime25781083,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_43 : Entry := (43,[3,2932031007403,83,3])
private theorem r2_43_ok : Valid 2 r2_43 :=
  entry 2 43 _ (by decide) ⟨prime3,⟨prime2932031007403,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_50 : Entry := (50,[41,3,101,3])
private theorem r2_50_ok : Valid 2 r2_50 :=
  entry 2 50 _ (by decide) ⟨prime41,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_54 : Entry := (54,[13,246241,123121,61561,30781,15391,13])
private theorem r2_54_ok : Valid 2 r2_54 :=
  entry 2 54 _ (by decide) ⟨prime13,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_58 : Entry := (58,[107367629,3,421,211,53,3])
private theorem r2_58_ok : Valid 2 r2_58 :=
  entry 2 58 _ (by decide) ⟨prime107367629,⟨prime3,⟨prime421,⟨prime211,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_61 : Entry := (61,[3,768614336404564651,2833,109,11,3])
private theorem r2_61_ok : Valid 2 r2_61 :=
  entry 2 61 _ (by decide) ⟨prime3,⟨prime768614336404564651,⟨prime2833,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_66 : Entry := (66,[13,7,2113,7])
private theorem r2_66_ok : Valid 2 r2_66 :=
  entry 2 66 _ (by decide) ⟨prime13,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_67 : Entry := (67,[7327657,13,7,281833,7])
private theorem r2_67_ok : Valid 2 r2_67 :=
  entry 2 67 _ (by decide) ⟨prime7327657,⟨prime13,⟨prime7,⟨prime281833,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_79 : Entry := (79,[3,201487636602438195784363,43,11,3])
private theorem r2_79_ok : Valid 2 r2_79 :=
  entry 2 79 _ (by decide) ⟨prime3,⟨prime201487636602438195784363,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_103 : Entry := (103,[3,415141630193,3])
private theorem r2_103_ok : Valid 2 r2_103 :=
  entry 2 103 _ (by decide) ⟨prime3,⟨prime415141630193,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r2_106 : Entry := (106,[15358129,1535813,3,3])
private theorem r2_106_ok : Valid 2 r2_106 :=
  entry 2 106 _ (by decide) ⟨prime15358129,⟨prime1535813,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_109 : Entry := (109,[104124649,7,97,7])
private theorem r2_109_ok : Valid 2 r2_109 :=
  entry 2 109 _ (by decide) ⟨prime104124649,⟨prime7,⟨prime97,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_110 : Entry := (110,[41,7,2113,7])
private theorem r2_110_ok : Valid 2 r2_110 :=
  entry 2 110 _ (by decide) ⟨prime41,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_127 : Entry := (127,[3,56713727820156410577229101238628035243,11,3])
private theorem r2_127_ok : Valid 2 r2_127 :=
  entry 2 127 _ (by decide) ⟨prime3,⟨prime56713727820156410577229101238628035243,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_128 : Entry := (128,[59649589127497217,3,733,367,23,3])
private theorem r2_128_ok : Valid 2 r2_128 :=
  entry 2 128 _ (by decide) ⟨prime59649589127497217,⟨prime3,⟨prime733,⟨prime367,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_139 : Entry := (139,[3,4506937,17,3])
private theorem r2_139_ok : Valid 2 r2_139 :=
  entry 2 139 _ (by decide) ⟨prime3,⟨prime4506937,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_142 : Entry := (142,[569,19,148587949,424537,37,19])
private theorem r2_142_ok : Valid 2 r2_142 :=
  entry 2 142 _ (by decide) ⟨prime569,⟨prime19,⟨prime148587949,⟨prime424537,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_151 : Entry := (151,[3,18717738334417,2351,3])
private theorem r2_151_ok : Valid 2 r2_151 :=
  entry 2 151 _ (by decide) ⟨prime3,⟨prime18717738334417,⟨prime2351,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_163 : Entry := (163,[3,11281292593,11,3])
private theorem r2_163_ok : Valid 2 r2_163 :=
  entry 2 163 _ (by decide) ⟨prime3,⟨prime11281292593,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_166 : Entry := (166,[13063537,6531769,7,4057,2029,7])
private theorem r2_166_ok : Valid 2 r2_166 :=
  entry 2 166 _ (by decide) ⟨prime13063537,⟨prime6531769,⟨prime7,⟨prime4057,⟨prime2029,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_199 : Entry := (199,[3,267823007376498379256993682056860433753700498963798805883563,197002597249,43,11,3])
private theorem r2_199_ok : Valid 2 r2_199 :=
  entry 2 199 _ (by decide) ⟨prime3,⟨prime267823007376498379256993682056860433753700498963798805883563,⟨prime197002597249,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_223 : Entry := (223,[3,219256122131,3])
private theorem r2_223_ok : Valid 2 r2_223 :=
  entry 2 223 _ (by decide) ⟨prime3,⟨prime219256122131,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r2_229 : Entry := (229,[3,18754643,3])
private theorem r2_229_ok : Valid 2 r2_229 :=
  entry 2 229 _ (by decide) ⟨prime3,⟨prime18754643,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r2_242 : Entry := (242,[3389,3,113,3])
private theorem r2_242_ok : Valid 2 r2_242 :=
  entry 2 242 _ (by decide) ⟨prime3389,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_256 : Entry := (256,[1238926361552897,3,206487726925483,11621,3])
private theorem r2_256_ok : Valid 2 r2_256 :=
  entry 2 256 _ (by decide) ⟨prime1238926361552897,⟨prime3,⟨prime206487726925483,⟨prime11621,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r2_262 : Entry := (262,[269665073,3,3])
private theorem r2_262_ok : Valid 2 r2_262 :=
  entry 2 262 _ (by decide) ⟨prime269665073,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r2_277 : Entry := (277,[3,25792643401363,113,3])
private theorem r2_277_ok : Valid 2 r2_277 :=
  entry 2 277 _ (by decide) ⟨prime3,⟨prime25792643401363,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_302 : Entry := (302,[130530323901899210670077,3,293,3])
private theorem r2_302_ok : Valid 2 r2_302 :=
  entry 2 302 _ (by decide) ⟨prime130530323901899210670077,⟨prime3,⟨prime293,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_307 : Entry := (307,[3,1249678499,3])
private theorem r2_307_ok : Valid 2 r2_307 :=
  entry 2 307 _ (by decide) ⟨prime3,⟨prime1249678499,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r2_313 : Entry := (313,[3,5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731,64067,3])
private theorem r2_313_ok : Valid 2 r2_313 :=
  entry 2 313 _ (by decide) ⟨prime3,⟨prime5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731,⟨prime64067,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_314 : Entry := (314,[2790467761,1493,3,3])
private theorem r2_314_ok : Valid 2 r2_314 :=
  entry 2 314 _ (by decide) ⟨prime2790467761,⟨prime1493,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r2_334 : Entry := (334,[75005713,23,3,232937,3])
private theorem r2_334_ok : Valid 2 r2_334 :=
  entry 2 334 _ (by decide) ⟨prime75005713,⟨prime23,⟨prime3,⟨prime232937,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

def two : List Entry := [r2_30,r2_31,r2_37,r2_43,r2_50,r2_54,r2_58,r2_61,r2_66,r2_67,r2_79,r2_103,r2_106,r2_109,r2_110,r2_127,r2_128,r2_139,r2_142,r2_151,r2_163,r2_166,r2_199,r2_223,r2_229,r2_242,r2_256,r2_262,r2_277,r2_302,r2_307,r2_313,r2_314,r2_334]
theorem two_ok : AllValid 2 two := ⟨r2_30_ok,⟨r2_31_ok,⟨r2_37_ok,⟨r2_43_ok,⟨r2_50_ok,⟨r2_54_ok,⟨r2_58_ok,⟨r2_61_ok,⟨r2_66_ok,⟨r2_67_ok,⟨r2_79_ok,⟨r2_103_ok,⟨r2_106_ok,⟨r2_109_ok,⟨r2_110_ok,⟨r2_127_ok,⟨r2_128_ok,⟨r2_139_ok,⟨r2_142_ok,⟨r2_151_ok,⟨r2_163_ok,⟨r2_166_ok,⟨r2_199_ok,⟨r2_223_ok,⟨r2_229_ok,⟨r2_242_ok,⟨r2_256_ok,⟨r2_262_ok,⟨r2_277_ok,⟨r2_302_ok,⟨r2_307_ok,⟨r2_313_ok,⟨r2_314_ok,⟨r2_334_ok,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def twoSurvivors : List ℕ := [0,1,2,6,10,18,22]
theorem two_scan : (List.range 341).all (fun e ↦
    !passesAll CoupledTable.two two e || twoSurvivors.contains e)=true := by decide +kernel

private def r5_14 : Entry := (14,[13,234750601,5953,13])
private theorem r5_14_ok : Valid 5 r5_14 :=
  entry 5 14 _ (by decide) ⟨prime13,⟨prime234750601,⟨prime5953,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r5_28 : Entry := (28,[59509429687890001,29754714843945001,83,7,7679233,769,7])
private theorem r5_28_ok : Valid 5 r5_28 :=
  entry 5 28 _ (by decide) ⟨prime59509429687890001,⟨prime29754714843945001,⟨prime83,⟨prime7,⟨prime7679233,⟨prime769,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_38 : Entry := (38,[4885168129,14737,7369,11,3,67,17,3])
private theorem r5_38_ok : Valid 5 r5_38 :=
  entry 5 38 _ (by decide) ⟨prime4885168129,⟨prime14737,⟨prime7369,⟨prime11,⟨prime3,⟨prime67,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_44 : Entry := (44,[9080418348371887359375390001,4540209174185943679687695001,31199796233,3,3])
private theorem r5_44_ok : Valid 5 r5_44 :=
  entry 5 44 _ (by decide) ⟨prime9080418348371887359375390001,⟨prime4540209174185943679687695001,⟨prime31199796233,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_46 : Entry := (46,[13,5465713352000770660547109750601,2732856676000385330273554875301,13])
private theorem r5_46_ok : Valid 5 r5_46 :=
  entry 5 46 _ (by decide) ⟨prime13,⟨prime5465713352000770660547109750601,⟨prime2732856676000385330273554875301,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r5_58 : Entry := (58,[13,7,1334402673828313149547634216455312875601,163,41,7])
private theorem r5_58_ok : Valid 5 r5_58 :=
  entry 5 58 _ (by decide) ⟨prime13,⟨prime7,⟨prime1334402673828313149547634216455312875601,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_62 : Entry := (62,[13,7,8124604717965111529,7])
private theorem r5_62_ok : Valid 5 r5_62 :=
  entry 5 62 _ (by decide) ⟨prime13,⟨prime7,⟨prime8124604717965111529,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r5_64 : Entry := (64,[769,11,3,3666499598977,113,3])
private theorem r5_64_ok : Valid 5 r5_64 :=
  entry 5 64 _ (by decide) ⟨prime769,⟨prime11,⟨prime3,⟨prime3666499598977,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_67 : Entry := (67,[3,11293772630057337854244300009061892827351888021,7717,17,3])
private theorem r5_67_ok : Valid 5 r5_67 :=
  entry 5 67 _ (by decide) ⟨prime3,⟨prime11293772630057337854244300009061892827351888021,⟨prime7717,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_73 : Entry := (73,[3,63554310563,3])
private theorem r5_73_ok : Valid 5 r5_73 :=
  entry 5 73 _ (by decide) ⟨prime3,⟨prime63554310563,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r5_76 : Entry := (76,[457,229,23,3,21363981507860375753,3])
private theorem r5_76_ok : Valid 5 r5_76 :=
  entry 5 76 _ (by decide) ⟨prime457,⟨prime229,⟨prime23,⟨prime3,⟨prime21363981507860375753,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_79 : Entry := (79,[3,18251687,3])
private theorem r5_79_ok : Valid 5 r5_79 :=
  entry 5 79 _ (by decide) ⟨prime3,⟨prime18251687,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def r5_92 : Entry := (92,[150220315444217,3,41039,3])
private theorem r5_92_ok : Valid 5 r5_92 :=
  entry 5 92 _ (by decide) ⟨prime150220315444217,⟨prime3,⟨prime41039,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r5_103 : Entry := (103,[3,164346021921044126127443451100580464515251340647713125993808110555013021,11,3])
private theorem r5_103_ok : Valid 5 r5_103 :=
  entry 5 103 _ (by decide) ⟨prime3,⟨prime164346021921044126127443451100580464515251340647713125993808110555013021,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def r5_106 : Entry := (106,[13,7,8871726015923707071209,295724200530790235707,7])
private theorem r5_106_ok : Valid 5 r5_106 :=
  entry 5 106 _ (by decide) ⟨prime13,⟨prime7,⟨prime8871726015923707071209,⟨prime295724200530790235707,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_118 : Entry := (118,[1157409822348098469384602128957288052006070702052516944254770910797210840078500601,59113,11,3,2687,3])
private theorem r5_118_ok : Valid 5 r5_118 :=
  entry 5 118 _ (by decide) ⟨prime1157409822348098469384602128957288052006070702052516944254770910797210840078500601,⟨prime59113,⟨prime11,⟨prime3,⟨prime2687,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_124 : Entry := (124,[751114601164400963558298106851275193494354988352771579238818981647550964507812890001,193,97,7,7])
private theorem r5_124_ok : Valid 5 r5_124 :=
  entry 5 124 _ (by decide) ⟨prime751114601164400963558298106851275193494354988352771579238818981647550964507812890001,⟨prime193,⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def r5_139 : Entry := (139,[3,172694671812043,23,3])
private theorem r5_139_ok : Valid 5 r5_139 :=
  entry 5 139 _ (by decide) ⟨prime3,⟨prime172694671812043,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

def five : List Entry := [r5_14,r5_28,r5_38,r5_44,r5_46,r5_58,r5_62,r5_64,r5_67,r5_73,r5_76,r5_79,r5_92,r5_103,r5_106,r5_118,r5_124,r5_139]
theorem five_ok : AllValid 5 five := ⟨r5_14_ok,⟨r5_28_ok,⟨r5_38_ok,⟨r5_44_ok,⟨r5_46_ok,⟨r5_58_ok,⟨r5_62_ok,⟨r5_64_ok,⟨r5_67_ok,⟨r5_73_ok,⟨r5_76_ok,⟨r5_79_ok,⟨r5_92_ok,⟨r5_103_ok,⟨r5_106_ok,⟨r5_118_ok,⟨r5_124_ok,⟨r5_139_ok,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def fiveSurvivors : List ℕ := [0,1,2,4]
theorem five_scan : (List.range 151).all (fun e ↦
    !passesAll CoupledTable.five five e || fiveSurvivors.contains e)=true := by decide +kernel

end FiniteAxisTable
#print axioms FiniteAxisTable.two_ok
#print axioms FiniteAxisTable.five_ok
#print axioms FiniteAxisTable.two_scan
#print axioms FiniteAxisTable.five_scan
