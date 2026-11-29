import CoupledRows
import JointBands

/-! Extra certificates for even exponents and for two ranges of the exponent of five.
Regenerate with build_coupled_sieve.py. Each prime and trace is checked in the kernel. -/

namespace CoupledTable
open SieveProfiles CoupledRows JointBands

private theorem join_testRow {z s : ℕ} {r t : Row}
    (a : testRow z s r=true) (b : testRow z s t=true) : testRow z s (r++t)=true := by
  simpa only [testRow,List.all_append,Bool.and_eq_true] using And.intro a b

private theorem join_crossCheck {f : ℕ} {r t : Row}
    (a : crossCheck f r=true) (b : crossCheck f t=true) : crossCheck f (r++t)=true := by
  simpa only [crossCheck,List.all_append,Bool.and_eq_true] using And.intro a b

private theorem joinRows {z s : ℕ} {r : Row} {rs : List Row}
    (a : testRow z s r=true) (b : certified z (2*s) rs=true) :
    certified z s (r::rs)=true := by simp [certified,a,b]

private def row2_1_0 : Row := [(241,[2640397,1320199,23,3,41,3]),(523,[8369,3,3]),(541,[1281089,3,42703,17,3])]
private theorem row2_1_0_ok : testRow 2 2 row2_1_0=true := by decide +kernel
private def row2_1_1 : Row := [(563,[51797,3,89,3]),(569,[47797,23899,239,3,170701,89,3]),(571,[2384497,47,3,25367,3])]
private theorem row2_1_1_ok : testRow 2 2 row2_1_1=true := by decide +kernel
private def row2_1_2 : Row := [(577,[2309,3,11,3]),(587,[35221,11,3,1601,3]),(599,[4793,3,17,3])]
private theorem row2_1_2_ok : testRow 2 2 row2_1_2=true := by decide +kernel
private def row2_1_3 : Row := [(601,[7213,3607,11,3,41,3]),(617,[86381,3,3]),(619,[2477,3,59,3])]
private theorem row2_1_3_ok : testRow 2 2 row2_1_3=true := by decide +kernel
private def row2_1_4 : Row := [(631,[328121,3,3]),(647,[854041,53,3,3]),(659,[5273,3,3])]
private theorem row2_1_4_ok : testRow 2 2 row2_1_4=true := by decide +kernel
private def row2_1_5 : Row := [(673,[2693,3,449,3]),(677,[5417,3,3]),(691,[11057,97,7,7])]
private theorem row2_1_5_ok : testRow 2 2 row2_1_5=true := by decide +kernel
private def row2_1_6 : Row := [(709,[2837,3,11,3]),(719,[8629,863,3,3]),(727,[2909,97,7,7])]
private theorem row2_1_6_ok : testRow 2 2 row2_1_6=true := by decide +kernel
private def row2_1_7 : Row := [(733,[627449,3,47,3]),(739,[2957,3,17,3]),(751,[9013,4507,7,7])]
private theorem row2_1_7_ok : testRow 2 2 row2_1_7=true := by decide +kernel
private def row2_1_8 : Row := [(761,[9133,4567,571,11,3,82189,8219,3]),(773,[9277,4639,29,3,961613,3]),(787,[47221,7,3373,7])]
private theorem row2_1_8_ok : testRow 2 2 row2_1_8=true := by decide +kernel
private def row2_1_9 : Row := [(809,[6473,3,83,3]),(823,[19753,17,3,3]),(827,[148861,7,7])]
private theorem row2_1_9_ok : testRow 2 2 row2_1_9=true := by decide +kernel
private def row2_1_10 : Row := [(853,[3413,3,569,3]),(859,[41233,53,3,3]),(877,[136813,67,17,3,3])]
private theorem row2_1_10_ok : testRow 2 2 row2_1_10=true := by decide +kernel
private def row2_1_11 : Row := [(881,[292493,3,29,3]),(883,[3533,19,10597,757,379,19]),(911,[29153,3,43,11,3])]
private theorem row2_1_11_ok : testRow 2 2 row2_1_11=true := by decide +kernel
private def row2_1_12 : Row := [(919,[3677,3,613,307,11,3]),(929,[7433,3,3]),(937,[802073,7,13,7])]
private theorem row2_1_12_ok : testRow 2 2 row2_1_12=true := by decide +kernel
private def row2_1_13 : Row := [(947,[189401,3,31567,1973,3]),(967,[328781,3,1481,3]),(971,[19421,3,3])]
private theorem row2_1_13_ok : testRow 2 2 row2_1_13=true := by decide +kernel
private def row2_1_14 : Row := [(991,[27749,3,47569,67,17,3]),(997,[3989,3,23929,2393,3]),(1009,[12109,173,3,29,3])]
private theorem row2_1_14_ok : testRow 2 2 row2_1_14=true := by decide +kernel
def row2_1 : Row := row2_1_0++(row2_1_1++(row2_1_2++(row2_1_3++(row2_1_4++(row2_1_5++(row2_1_6++(row2_1_7++(row2_1_8++(row2_1_9++(row2_1_10++(row2_1_11++(row2_1_12++(row2_1_13++(row2_1_14++([])))))))))))))))
theorem row2_1_ok : testRow 2 2 row2_1=true := join_testRow row2_1_0_ok (join_testRow row2_1_1_ok (join_testRow row2_1_2_ok (join_testRow row2_1_3_ok (join_testRow row2_1_4_ok (join_testRow row2_1_5_ok (join_testRow row2_1_6_ok (join_testRow row2_1_7_ok (join_testRow row2_1_8_ok (join_testRow row2_1_9_ok (join_testRow row2_1_10_ok (join_testRow row2_1_11_ok (join_testRow row2_1_12_ok (join_testRow row2_1_13_ok (join_testRow row2_1_14_ok (rfl)))))))))))))))

private def extra_two : List Row := [[],row2_1,[],[],[],[],[],[]]
private theorem ok_two : certified 2 1 extra_two=true := joinRows rfl (joinRows row2_1_ok (joinRows rfl (joinRows rfl (joinRows rfl (joinRows rfl (joinRows rfl (joinRows rfl (rfl))))))))
def two := extend extra_two SieveTable.two
theorem two_ok : certified 2 1 two=true := extend_ok _ _ ok_two SieveTable.two_ok

private def row5_1_0 : Row := [(191,[1053557,3,3]),(251,[13,2448757,13]),(487,[37013,3,1162957,29,3])]
private theorem row5_1_0_ok : testRow 5 2 row5_1_0=true := by decide +kernel
private def row5_1_1 : Row := [(547,[13,7,894893,7]),(569,[13,2362489,13]),(577,[43853,3,7309,17,3])]
private theorem row5_1_1_ok : testRow 5 2 row5_1_1=true := by decide +kernel
private def row5_1_2 : Row := [(619,[13,7,2477,7]),(643,[7717,17,3,3]),(653,[1705637,3,11,3])]
private theorem row5_1_2_ok : testRow 5 2 row5_1_2=true := by decide +kernel
private def row5_1_3 : Row := [(673,[2693,3,449,3]),(677,[13,7,24373,7]),(691,[13,8293,13])]
private theorem row5_1_3_ok : testRow 5 2 row5_1_3=true := by decide +kernel
private def row5_1_4 : Row := [(709,[2837,3,11,3]),(739,[2957,3,17,3]),(743,[891601,89,3,3])]
private theorem row5_1_4_ok : testRow 5 2 row5_1_4=true := by decide +kernel
private def row5_1_5 : Row := [(757,[18169,23,3,2080237,1040119,26003,3]),(761,[13,9133,4567,571,13]),(787,[22037,3,3673,11,3])]
private theorem row5_1_5_ok : testRow 5 2 row5_1_5=true := by decide +kernel
private def row5_1_6 : Row := [(809,[25889,3,863,3]),(853,[3413,3,569,3]),(857,[13,92557,46279,13])]
private theorem row5_1_6_ok : testRow 5 2 row5_1_6=true := by decide +kernel
private def row5_1_7 : Row := [(863,[103561,53,3,3]),(877,[210481,29,3,191,3]),(887,[60317,3,3])]
private theorem row5_1_7_ok : testRow 5 2 row5_1_7=true := by decide +kernel
private def row5_1_8 : Row := [(919,[13,7,3677,613,307,7]),(997,[27917,3,3]),(1009,[13,7,605401,7])]
private theorem row5_1_8_ok : testRow 5 2 row5_1_8=true := by decide +kernel
def row5_1 : Row := row5_1_0++(row5_1_1++(row5_1_2++(row5_1_3++(row5_1_4++(row5_1_5++(row5_1_6++(row5_1_7++(row5_1_8++([])))))))))
theorem row5_1_ok : testRow 5 2 row5_1=true := join_testRow row5_1_0_ok (join_testRow row5_1_1_ok (join_testRow row5_1_2_ok (join_testRow row5_1_3_ok (join_testRow row5_1_4_ok (join_testRow row5_1_5_ok (join_testRow row5_1_6_ok (join_testRow row5_1_7_ok (join_testRow row5_1_8_ok (rfl)))))))))

private def row5_2_0 : Row := [(97,[2558473,23,3,55619,3]),(467,[2234129,3,74471,3]),(521,[162553,17,3,3])]
private theorem row5_2_0_ok : testRow 5 4 row5_2_0=true := by decide +kernel
private def row5_2_1 : Row := [(523,[8369,3,3]),(541,[25969,7,7]),(557,[4457,3,743,3])]
private theorem row5_2_1_ok : testRow 5 4 row5_2_1=true := by decide +kernel
private def row5_2_2 : Row := [(577,[50777,3,3]),(599,[4793,3,17,3]),(619,[163417,101,3,17,3])]
private theorem row5_2_2_ok : testRow 5 4 row5_2_2=true := by decide +kernel
private def row5_2_3 : Row := [(631,[45433,22717,307,11,1953577,11]),(641,[35897,193,97,7,7]),(659,[5273,3,3])]
private theorem row5_2_3_ok : testRow 5 4 row5_2_3=true := by decide +kernel
private def row5_2_4 : Row := [(677,[5417,3,3]),(727,[174481,11,11]),(733,[170057,3,4049,3])]
private theorem row5_2_4_ok : testRow 5 4 row5_2_4=true := by decide +kernel
private def row5_2_5 : Row := [(739,[17737,7,7]),(757,[308857,11,3,101,3]),(761,[36529,281,3,47,3])]
private theorem row5_2_5_ok : testRow 5 4 row5_2_5=true := by decide +kernel
private def row5_2_6 : Row := [(809,[6473,3,83,3]),(811,[304937,3,3]),(821,[59113,11,3,2687,3])]
private theorem row5_2_6_ok : testRow 5 4 row5_2_6=true := by decide +kernel
private def row5_2_7 : Row := [(827,[66161,3,11027,3]),(839,[26849,3,179,3]),(853,[13649,7,13,7])]
private theorem row5_2_7_ok : testRow 5 4 row5_2_7=true := by decide +kernel
private def row5_2_8 : Row := [(857,[6857,3,3]),(881,[211441,11,3,1373,3]),(887,[219977,3,3])]
private theorem row5_2_8_ok : testRow 5 4 row5_2_8=true := by decide +kernel
private def row5_2_9 : Row := [(911,[925577,3,3]),(929,[7433,3,3]),(937,[652153,17,3,3])]
private theorem row5_2_9_ok : testRow 5 4 row5_2_9=true := by decide +kernel
private def row5_2_10 : Row := [(947,[7577,3,3]),(977,[7817,3,1303,163,41,3]),(997,[135593,3,3])]
private theorem row5_2_10_ok : testRow 5 4 row5_2_10=true := by decide +kernel
private def row5_2_11 : Row := [(1009,[88793,3,3])]
private theorem row5_2_11_ok : testRow 5 4 row5_2_11=true := by decide +kernel
def row5_2 : Row := row5_2_0++(row5_2_1++(row5_2_2++(row5_2_3++(row5_2_4++(row5_2_5++(row5_2_6++(row5_2_7++(row5_2_8++(row5_2_9++(row5_2_10++(row5_2_11++([]))))))))))))
theorem row5_2_ok : testRow 5 4 row5_2=true := join_testRow row5_2_0_ok (join_testRow row5_2_1_ok (join_testRow row5_2_2_ok (join_testRow row5_2_3_ok (join_testRow row5_2_4_ok (join_testRow row5_2_5_ok (join_testRow row5_2_6_ok (join_testRow row5_2_7_ok (join_testRow row5_2_8_ok (join_testRow row5_2_9_ok (join_testRow row5_2_10_ok (join_testRow row5_2_11_ok (rfl))))))))))))

private def row5_6_0 : Row := [(7,[769,11,3,2195201,3]),(31,[769,11,3,2019713,3]),(53,[769,11,3,1350017,3])]
private theorem row5_6_0_ok : testRow 5 64 row5_6_0=true := by decide +kernel
private def row5_6_1 : Row := [(61,[769,11,3,2553217,29,3]),(67,[769,11,3,325889,3]),(73,[769,11,3,214913,3])]
private theorem row5_6_1_ok : testRow 5 64 row5_6_1=true := by decide +kernel
def row5_6 : Row := row5_6_0++(row5_6_1++([]))
theorem row5_6_ok : testRow 5 64 row5_6=true := join_testRow row5_6_0_ok (join_testRow row5_6_1_ok (rfl))

private def extra_five : List Row := [[],row5_1,row5_2,[],[],[],row5_6,[]]
private theorem ok_five : certified 5 1 extra_five=true := joinRows rfl (joinRows row5_1_ok (joinRows row5_2_ok (joinRows rfl (joinRows rfl (joinRows rfl (joinRows row5_6_ok (joinRows rfl (rfl))))))))
def five := extend extra_five SieveTable.five
theorem five_ok : certified 5 1 five=true := extend_ok _ _ ok_five SieveTable.five_ok

private def cross2_0 : Row := [(3,[13,13]),(5,[13,7,41,7]),(11,[13,7,2113,7])]
private theorem cross2_0_ok : crossCheck 2 cross2_0=true := by decide +kernel
private def cross2_1 : Row := [(199,[13,7,797,7]),(521,[13,7,16673,7]),(863,[13,62137,31069,13])]
private theorem cross2_1_ok : crossCheck 2 cross2_1=true := by decide +kernel
def cross2 : Row := cross2_0++(cross2_1++([]))
theorem cross2_ok : crossCheck 2 cross2=true := join_crossCheck cross2_0_ok (join_crossCheck cross2_1_ok (rfl))

private def cross64_0 : Row := [(3,[13,7,769,7]),(5,[41,7,769,7]),(11,[769,7,2113,7])]
private theorem cross64_0_ok : crossCheck 64 cross64_0=true := by decide +kernel
private def cross64_1 : Row := [(71,[569,3,769,11,3]),(199,[769,11,3,797,3]),(227,[769,11,5449,109,11])]
private theorem cross64_1_ok : crossCheck 64 cross64_1=true := by decide +kernel
private def cross64_2 : Row := [(229,[769,11,2749,11]),(521,[769,11,3,16673,3]),(863,[769,7,62137,31069,13,7])]
private theorem cross64_2_ok : crossCheck 64 cross64_2=true := by decide +kernel
def cross64 : Row := cross64_0++(cross64_1++(cross64_2++([])))
theorem cross64_ok : crossCheck 64 cross64=true := join_crossCheck cross64_0_ok (join_crossCheck cross64_1_ok (join_crossCheck cross64_2_ok (rfl)))

def period : ℕ := 534072346853496277628594378761245921016697006777096035090698119300402078685200291776521752867406290980727140249855410783343560565850473979829778811153563007564815358301746997759489475343853222857153467096181049742359167732912668120985802600701387591701306911540963472413416441570838160114169080029948859857380731479060272027917599927311519276863266023904845467850856318622893661440
def evenLevels (i : ℕ) := decide (i≠0)
def otherLevels (i : ℕ) := decide (i≠0 ∧ i≠1 ∧ i≠6)
def aBase := bandFor two evenLevels
def aTwo := bandFor (conditional cross2 two) evenLevels
def aSixtyFour := bandFor (conditional cross64 two) evenLevels
def bOther := bandFor five otherLevels
def bTwo := bandFor five (fun i ↦ i==1)
def bSixtyFour := bandFor five (fun i ↦ i==6)

theorem aBase_aligned : aligned aBase.rows period=true := by decide +kernel
theorem aBase_count : mass aBase period=58431834492133137178901390401247347974067413495576209391438656034355965651794612419830252062880996589523922041549195596778619076310878719676835514699627797009225186223655918387458073694432889733142566452677701442225918071275723098168041999317167650572631870802496166445404214994203654511542294870261981749213444670325327957748762740319882650288136746203262131845468314715405465965 := by decide +kernel
theorem aTwo_aligned : aligned aTwo.rows period=true := by decide +kernel
theorem aTwo_count : mass aTwo period=29949063725757445892391716862014759368113411536743598939589202103825728591875526750186468358295487528956682398913712149182843420443127844331173945917942915407791492822828007935110211133590063347912937224607155579359851090661290868467950086823621352043976123294492367664093219093259998422259780301278542692099951175936898787492214946855392264552456746203262131845468314715405465965 := by decide +kernel
theorem aSixtyFour_aligned : aligned aSixtyFour.rows period=true := by decide +kernel
theorem aSixtyFour_count : mass aSixtyFour period=29349644912613854421115609422652266474692159986001983308740824405189510935382101955801401830395336652468306403691752962501525482802566717525606281224136121256518733546878264803813160205328435593483498489738335825273454208699097411826365893694715314567946032069267940149018797932252176294558488272842103611283903471673970146544657992995172558798856746203262131845468314715405465965 := by decide +kernel
theorem bOther_aligned : aligned bOther.rows period=true := by decide +kernel
theorem bOther_count : mass bOther period=24536324869624589725759456434670494185956427772510302957783143823180503405583327863667280821288607828055902407695465936174478223749127545566933433467409479063060442364711568287760714888952923803957472158294039742896275753719845346213154646026507671480440447862189947589084064321583875205105065049823908146400831785388416682116432234948426698271579164317181521808792407494620678365 := by decide +kernel
theorem bTwo_aligned : aligned bTwo.rows period=true := by decide +kernel
theorem bTwo_count : mass bTwo period=38839282922519660870091314593600464683735716491416365451396065213868571850991167311811463944482808325307398617506022113050657640322167265937841115555662008031076038369403183586103535833833381546524084939275011453792775212653377487992996646743029556682375233937057743056445551061213845143005546557319997858215543778630306462616264472678866308660891534491648000000000000000000000000 := by decide +kernel
theorem bSixtyFour_aligned : aligned bSixtyFour.rows period=true := by decide +kernel
theorem bSixtyFour_count : mass bSixtyFour period=1932063446323665992632081582337335068418440723301773607966521445732294374213791972126279975252941733341866939952319202316066989204741113643842602424693021270202849521698886851519082076207715168760064636975206552045990283190612731390342367925399739758535987078751835520203612357580098792041989643405737643686096118962630721562187410060569681431887555929137170966493989131517952000 := by decide +kernel
end CoupledTable
#print axioms CoupledTable.two_ok
#print axioms CoupledTable.five_ok
#print axioms CoupledTable.cross2_ok
#print axioms CoupledTable.cross64_ok
