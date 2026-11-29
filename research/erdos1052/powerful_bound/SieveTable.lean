import SieveCounts

/-! Prime collision certificates for exact 2-adic valuations of exponents.
Rebuild this module with build_sieve.py. Checks use the Lean kernel. -/

namespace SieveTable
open SieveProfiles

private theorem joinRow {z s : ℕ} {r t : Row}
    (left : testRow z s r=true) (right : testRow z s t=true) : testRow z s (r++t)=true := by
  unfold testRow at *
  rw [List.all_append,left,right]; rfl

private theorem joinChecks {z s : ℕ} {r : Row} {rs : List Row}
    (first : testRow z s r=true) (rest : certified z (2*s) rs=true) :
    certified z s (r::rs)=true := by simp [certified,first,rest]

private def row2_0_0 : Row := [(3,[3,3]),(5,[3,11,3]),(7,[3,43,11,3]),(11,[3,683,3])]
private theorem row2_0_0_ok : testRow 2 1 row2_0_0=true := by decide +kernel
private def row2_0_1 : Row := [(13,[3,2731,683,3]),(17,[3,43691,3]),(19,[3,174763,43691,3]),(29,[3,59,3])]
private theorem row2_0_1_ok : testRow 2 1 row2_0_1=true := by decide +kernel
private def row2_0_2 : Row := [(41,[3,83,3]),(47,[3,283,71,3]),(53,[3,107,3]),(59,[3,2833,109,11,3])]
private theorem row2_0_2_ok : testRow 2 1 row2_0_2=true := by decide +kernel
private def row2_0_3 : Row := [(73,[3,1753,877,439,11,3]),(83,[3,1163,3]),(89,[3,179,3]),(97,[3,971,3])]
private theorem row2_0_3_ok : testRow 2 1 row2_0_3=true := by decide +kernel
private def row2_0_4 : Row := [(107,[3,643,23,3]),(113,[3,227,3]),(131,[3,1049,3]),(137,[3,1097,3])]
private theorem row2_0_4_ok : testRow 2 1 row2_0_4=true := by decide +kernel
private def row2_0_5 : Row := [(149,[3,1193,3]),(157,[3,15073,7537,3769,29,3]),(173,[3,347,3]),(181,[3,1811,3])]
private theorem row2_0_5_ok : testRow 2 1 row2_0_5=true := by decide +kernel
private def row2_0_6 : Row := [(193,[3,6563,3]),(211,[3,4643,3]),(227,[3,297371,3]),(233,[3,467,3])]
private theorem row2_0_6_ok : testRow 2 1 row2_0_6=true := by decide +kernel
private def row2_0_7 : Row := [(239,[3,340337,3]),(241,[3,2411,3]),(251,[3,238451,3]),(263,[3,92051,3])]
private theorem row2_0_7_ok : testRow 2 1 row2_0_7=true := by decide +kernel
private def row2_0_8 : Row := [(271,[3,1627,11,3]),(281,[3,563,3]),(283,[3,1699,17,3]),(293,[3,587,3])]
private theorem row2_0_8_ok : testRow 2 1 row2_0_8=true := by decide +kernel
private def row2_0_9 : Row := [(311,[3,64067,3]),(331,[3,5297,3]),(337,[3,21569,3]),(367,[3,2203,29,3])]
private theorem row2_0_9_ok : testRow 2 1 row2_0_9=true := by decide +kernel
private def row2_0_10 : Row := [(373,[3,60427,15107,3]),(397,[3,13499,3]),(419,[3,5867,3]),(421,[3,4211,3])]
private theorem row2_0_10_ok : testRow 2 1 row2_0_10=true := by decide +kernel
private def row2_0_11 : Row := [(443,[3,48731,3]),(449,[3,194867,3]),(461,[3,99577,49789,383,3]),(479,[3,3833,3])]
private theorem row2_0_11_ok : testRow 2 1 row2_0_11=true := by decide +kernel
private def row2_0_12 : Row := [(499,[3,163673,3]),(509,[3,1019,3])]
private theorem row2_0_12_ok : testRow 2 1 row2_0_12=true := by decide +kernel
private def row2_0 : Row := row2_0_0++(row2_0_1++(row2_0_2++(row2_0_3++(row2_0_4++(row2_0_5++(row2_0_6++(row2_0_7++(row2_0_8++(row2_0_9++(row2_0_10++(row2_0_11++(row2_0_12))))))))))))
private theorem row2_0_ok : testRow 2 1 row2_0=true := joinRow row2_0_0_ok (joinRow row2_0_1_ok (joinRow row2_0_2_ok (joinRow row2_0_3_ok (joinRow row2_0_4_ok (joinRow row2_0_5_ok (joinRow row2_0_6_ok (joinRow row2_0_7_ok (joinRow row2_0_8_ok (joinRow row2_0_9_ok (joinRow row2_0_10_ok (joinRow row2_0_11_ok (row2_0_12_ok))))))))))))

private def row2_1_0 : Row := [(7,[29,3,113,3]),(13,[53,3,3]),(17,[137,3,23,3]),(19,[229,457,229])]
private theorem row2_1_0_ok : testRow 2 2 row2_1_0=true := by decide +kernel
private def row2_1_1 : Row := [(23,[277,139,7,1013,13,7]),(31,[5581,2791,349,7,8681,1447,181,7]),(37,[149,3,593,3]),(41,[10169,3,3])]
private theorem row2_1_1_ok : testRow 2 2 row2_1_1=true := by decide +kernel
private def row2_1_2 : Row := [(43,[173,3,29,3]),(47,[3761,3,3]),(59,[1181,3,197,3]),(61,[733,367,23,3,1709,3])]
private theorem row2_1_2_ok : testRow 2 2 row2_1_2=true := by decide +kernel
private def row2_1_3 : Row := [(67,[269,3,3]),(73,[293,7,7]),(79,[317,3,53,3]),(89,[1069,107,3,3])]
private theorem row2_1_3_ok : testRow 2 2 row2_1_3=true := by decide +kernel
private def row2_1_4 : Row := [(97,[389,3,3881,3]),(101,[809,3,3]),(103,[41201,3,3]),(107,[857,3,11,3])]
private theorem row2_1_4_ok : testRow 2 2 row2_1_4=true := by decide +kernel
private def row2_1_5 : Row := [(109,[5669,3,3]),(113,[58309,7,7]),(127,[509,3,17,3]),(137,[189061,94531,23633,3,3])]
private theorem row2_1_5_ok : testRow 2 2 row2_1_5=true := by decide +kernel
private def row2_1_6 : Row := [(139,[557,3,3]),(149,[1789,179,3,3]),(163,[653,3,109,11,3]),(181,[9413,3,3])]
private theorem row2_1_6_ok : testRow 2 2 row2_1_6=true := by decide +kernel
private def row2_1_7 : Row := [(191,[3821,7,7]),(193,[773,3,3]),(197,[4729,11,43,11]),(223,[11597,3,1933,967,11,3])]
private theorem row2_1_7_ok : testRow 2 2 row2_1_7=true := by decide +kernel
private def row2_1_8 : Row := [(233,[30757,7,13,7]),(251,[5021,3,3]),(263,[119929,67,17,3,3]),(269,[2153,3,359,3])]
private theorem row2_1_8_ok : testRow 2 2 row2_1_8=true := by decide +kernel
private def row2_1_9 : Row := [(277,[1109,3,232681,116341,58171,14543,3]),(281,[3373,241,11,11]),(293,[5861,3,977,3]),(307,[1229,3,41,3])]
private theorem row2_1_9_ok : testRow 2 2 row2_1_9=true := by decide +kernel
private def row2_1_10 : Row := [(311,[6221,3,17,3]),(313,[42569,3,3]),(331,[589181,3,11,3]),(337,[5393,3,29,3])]
private theorem row2_1_10_ok : testRow 2 2 row2_1_10=true := by decide +kernel
private def row2_1_11 : Row := [(347,[2777,3,463,29,3]),(349,[8377,59,3,71,3]),(359,[585889,41,3,1429,11,3]),(373,[1493,3,3])]
private theorem row2_1_11_ok : testRow 2 2 row2_1_11=true := by decide +kernel
private def row2_1_12 : Row := [(379,[4549,7,13,7]),(383,[4597,11,11]),(389,[17117,3,3]),(397,[11117,3,17,3])]
private theorem row2_1_12_ok : testRow 2 2 row2_1_12=true := by decide +kernel
private def row2_1_13 : Row := [(401,[3209,3,107,3]),(409,[1637,3,3]),(419,[53633,3,1277,3]),(431,[91373,97,7,7])]
private theorem row2_1_13_ok : testRow 2 2 row2_1_13=true := by decide +kernel
private def row2_1_14 : Row := [(433,[1733,3,17,3]),(439,[695377,37,9397,37]),(449,[3593,3,599,3]),(457,[71293,43,11,3,829,83,3])]
private theorem row2_1_14_ok : testRow 2 2 row2_1_14=true := by decide +kernel
private def row2_1_15 : Row := [(461,[14753,3,2459,3]),(467,[252181,18013,9007,563,3,47,3]),(487,[1949,3,7793,3]),(491,[3929,3,131,3])]
private theorem row2_1_15_ok : testRow 2 2 row2_1_15=true := by decide +kernel
private def row2_1_16 : Row := [(499,[1997,3,3]),(503,[10061,3,3]),(509,[4073,7,97,7])]
private theorem row2_1_16_ok : testRow 2 2 row2_1_16=true := by decide +kernel
private def row2_1 : Row := row2_1_0++(row2_1_1++(row2_1_2++(row2_1_3++(row2_1_4++(row2_1_5++(row2_1_6++(row2_1_7++(row2_1_8++(row2_1_9++(row2_1_10++(row2_1_11++(row2_1_12++(row2_1_13++(row2_1_14++(row2_1_15++(row2_1_16))))))))))))))))
private theorem row2_1_ok : testRow 2 2 row2_1=true := joinRow row2_1_0_ok (joinRow row2_1_1_ok (joinRow row2_1_2_ok (joinRow row2_1_3_ok (joinRow row2_1_4_ok (joinRow row2_1_5_ok (joinRow row2_1_6_ok (joinRow row2_1_7_ok (joinRow row2_1_8_ok (joinRow row2_1_9_ok (joinRow row2_1_10_ok (joinRow row2_1_11_ok (joinRow row2_1_12_ok (joinRow row2_1_13_ok (joinRow row2_1_14_ok (joinRow row2_1_15_ok (row2_1_16_ok))))))))))))))))

private def row2_2_0 : Row := [(1,[17,3,3])]
private theorem row2_2_0_ok : testRow 2 4 row2_2_0=true := by decide +kernel
private def row2_2 : Row := row2_2_0
private theorem row2_2_ok : testRow 2 4 row2_2=true := row2_2_0_ok

private def row2_3_0 : Row := [(1,[257,3,43,11,3])]
private theorem row2_3_0_ok : testRow 2 8 row2_3_0=true := by decide +kernel
private def row2_3 : Row := row2_3_0
private theorem row2_3_ok : testRow 2 8 row2_3=true := row2_3_0_ok

private def row2_4_0 : Row := [(1,[65537,3,3])]
private theorem row2_4_0_ok : testRow 2 16 row2_4_0=true := by decide +kernel
private def row2_4 : Row := row2_4_0
private theorem row2_4_ok : testRow 2 16 row2_4=true := row2_4_0_ok

private def row2_5_0 : Row := [(1,[641,3,107,3])]
private theorem row2_5_0_ok : testRow 2 32 row2_5_0=true := by decide +kernel
private def row2_5 : Row := row2_5_0
private theorem row2_5_ok : testRow 2 32 row2_5=true := row2_5_0_ok

private def row2_6_0 : Row := [(1,[274177,137089,13709,3,457,229,23,3])]
private theorem row2_6_0_ok : testRow 2 64 row2_6_0=true := by decide +kernel
private def row2_6 : Row := row2_6_0
private theorem row2_6_ok : testRow 2 64 row2_6=true := row2_6_0_ok

private def row2_7_0 : Row := [(7,[10753,283,71,3,3]),(11,[444929,3,14831,3]),(19,[19457,3,3]),(23,[70657,7,7])]
private theorem row2_7_0_ok : testRow 2 128 row2_7_0=true := by decide +kernel
private def row2_7 : Row := row2_7_0
private theorem row2_7_ok : testRow 2 128 row2_7=true := row2_7_0_ok

def two : List Row := [row2_0,row2_1,row2_2,row2_3,row2_4,row2_5,row2_6,row2_7]
theorem two_ok : certified 2 1 two=true := joinChecks row2_0_ok (joinChecks row2_1_ok (joinChecks row2_2_ok (joinChecks row2_3_ok (joinChecks row2_4_ok (joinChecks row2_5_ok (joinChecks row2_6_ok (joinChecks row2_7_ok (rfl))))))))

private def row5_0_0 : Row := [(3,[3,3]),(5,[3,521,3]),(7,[3,29,3]),(11,[3,23,3])]
private theorem row5_0_0_ok : testRow 5 1 row5_0_0=true := by decide +kernel
private def row5_0_1 : Row := [(13,[3,5227,1307,3]),(17,[3,3061,1531,383,3]),(19,[3,761,3]),(23,[3,47,3])]
private theorem row5_0_1_ok : testRow 5 1 row5_0_1=true := by decide +kernel
private def row5_0_2 : Row := [(31,[3,1303,163,41,3]),(37,[3,9103,569,3]),(41,[3,83,3]),(43,[3,9547,11,3])]
private theorem row5_0_2_ok : testRow 5 1 row5_0_2=true := by decide +kernel
private def row5_0_3 : Row := [(47,[3,2069,3]),(53,[3,107,3]),(59,[3,827,3]),(61,[3,367,23,3])]
private theorem row5_0_3_ok : testRow 5 1 row5_0_3=true := by decide +kernel
private def row5_0_4 : Row := [(71,[3,4261,2131,41,3]),(83,[3,167,3]),(97,[3,29683,41,3]),(107,[3,643,23,3])]
private theorem row5_0_4_ok : testRow 5 1 row5_0_4=true := by decide +kernel
private def row5_0_5 : Row := [(109,[3,19403,3]),(113,[3,227,3]),(127,[3,509,3]),(131,[3,263,3])]
private theorem row5_0_5_ok : testRow 5 1 row5_0_5=true := by decide +kernel
private def row5_0_6 : Row := [(137,[3,2741,3]),(149,[3,85229,3]),(173,[3,347,3]),(181,[3,1087,17,3])]
private theorem row5_0_6_ok : testRow 5 1 row5_0_6=true := by decide +kernel
private def row5_0_7 : Row := [(191,[3,383,3]),(193,[69481,7,7]),(199,[3,2389,239,3]),(233,[3,467,3])]
private theorem row5_0_7_ok : testRow 5 1 row5_0_7=true := by decide +kernel
private def row5_0_8 : Row := [(239,[3,17209,1721,3]),(241,[1447,181,7,13,7]),(251,[3,503,3]),(257,[3,176303,3])]
private theorem row5_0_8_ok : testRow 5 1 row5_0_8=true := by decide +kernel
private def row5_0_9 : Row := [(263,[3,119929,67,17,3]),(269,[3,8609,3]),(271,[3,1627,11,3]),(277,[3,1109,3])]
private theorem row5_0_9_ok : testRow 5 1 row5_0_9=true := by decide +kernel
private def row5_0_10 : Row := [(281,[3,563,3]),(283,[3,28867,1031,3]),(293,[3,587,3]),(307,[3,1229,3])]
private theorem row5_0_10_ok : testRow 5 1 row5_0_10=true := by decide +kernel
private def row5_0_11 : Row := [(311,[3,1867,467,3]),(331,[3,48989,3]),(353,[3,4943,3]),(379,[4549,7,13,7])]
private theorem row5_0_11_ok : testRow 5 1 row5_0_11=true := by decide +kernel
private def row5_0_12 : Row := [(401,[3,3209,3]),(421,[3,75781,5413,2707,677,3]),(431,[3,863,3]),(439,[3,471487,53,3])]
private theorem row5_0_12_ok : testRow 5 1 row5_0_12=true := by decide +kernel
private def row5_0_13 : Row := [(443,[3,887,3]),(449,[3,6287,3]),(457,[3,556627,3761,3]),(461,[3,9221,3])]
private theorem row5_0_13_ok : testRow 5 1 row5_0_13=true := by decide +kernel
private def row5_0_14 : Row := [(467,[3,2803,701,3]),(491,[3,983,3])]
private theorem row5_0_14_ok : testRow 5 1 row5_0_14=true := by decide +kernel
private def row5_0 : Row := row5_0_0++(row5_0_1++(row5_0_2++(row5_0_3++(row5_0_4++(row5_0_5++(row5_0_6++(row5_0_7++(row5_0_8++(row5_0_9++(row5_0_10++(row5_0_11++(row5_0_12++(row5_0_13++(row5_0_14))))))))))))))
private theorem row5_0_ok : testRow 5 1 row5_0=true := joinRow row5_0_0_ok (joinRow row5_0_1_ok (joinRow row5_0_2_ok (joinRow row5_0_3_ok (joinRow row5_0_4_ok (joinRow row5_0_5_ok (joinRow row5_0_6_ok (joinRow row5_0_7_ok (joinRow row5_0_8_ok (joinRow row5_0_9_ok (joinRow row5_0_10_ok (joinRow row5_0_11_ok (joinRow row5_0_12_ok (joinRow row5_0_13_ok (row5_0_14_ok))))))))))))))

private def row5_1_0 : Row := [(3,[13,7,601,7]),(5,[13,7,41,7]),(11,[89,3,3]),(13,[13,13])]
private theorem row5_1_0_ok : testRow 5 2 row5_1_0=true := by decide +kernel
private def row5_1_1 : Row := [(17,[13,7,1973,7]),(37,[9769,977,3,163,41,3]),(41,[193357,11,11]),(43,[173,3,29,3])]
private theorem row5_1_1_ok : testRow 5 2 row5_1_1=true := by decide +kernel
private def row5_1_2 : Row := [(47,[12409,17,3,3]),(61,[733,367,23,3,61001,3]),(67,[13,7,20369,7]),(71,[13,7,853,7])]
private theorem row5_1_2_ok : testRow 5 2 row5_1_2=true := by decide +kernel
private def row5_1_3 : Row := [(73,[13,7,293,7]),(79,[317,3,53,3]),(97,[13,7,25997,7]),(101,[809,3,3])]
private theorem row5_1_3_ok : testRow 5 2 row5_1_3=true := by decide +kernel
private def row5_1_4 : Row := [(107,[25253,3,3]),(127,[13,18797,13]),(131,[13,7,1049,7]),(139,[557,3,3])]
private theorem row5_1_4_ok : testRow 5 2 row5_1_4=true := by decide +kernel
private def row5_1_5 : Row := [(149,[13,7,244957,7]),(151,[13,7,7853,7]),(163,[653,3,109,11,3]),(181,[13,7,154213,83,7])]
private theorem row5_1_5_ok : testRow 5 2 row5_1_5=true := by decide +kernel
private def row5_1_6 : Row := [(193,[773,3,3]),(197,[13,7,21277,10639,7]),(199,[13,7,797,7]),(227,[27241,53,3,3])]
private theorem row5_1_6_ok : testRow 5 2 row5_1_6=true := by decide +kernel
private def row5_1_7 : Row := [(241,[13,7,28921,14461,7]),(269,[721997,3,3]),(271,[139837,29,3,2411,3]),(281,[272009,3,9067,2267,3])]
private theorem row5_1_7_ok : testRow 5 2 row5_1_7=true := by decide +kernel
private def row5_1_8 : Row := [(311,[3733,1867,467,3,3]),(317,[13,7,147089,4903,613,307,7]),(331,[13241,3,2207,3]),(367,[44041,19,19])]
private theorem row5_1_8_ok : testRow 5 2 row5_1_8=true := by decide +kernel
private def row5_1_9 : Row := [(373,[1493,3,3]),(379,[77317,67,17,3,3]),(389,[13,7,42013,7]),(401,[388169,3,3])]
private theorem row5_1_9_ok : testRow 5 2 row5_1_9=true := by decide +kernel
private def row5_1_10 : Row := [(409,[1637,3,3]),(419,[33521,37,19,151,19]),(433,[1733,3,17,3]),(443,[24809,3,827,3])]
private theorem row5_1_10_ok : testRow 5 2 row5_1_10=true := by decide +kernel
private def row5_1_11 : Row := [(449,[844121,3,269,3]),(463,[13,246317,673,337,13]),(467,[765881,3,3]),(491,[3929,3,131,3])]
private theorem row5_1_11_ok : testRow 5 2 row5_1_11=true := by decide +kernel
private def row5_1_12 : Row := [(499,[1997,3,3]),(503,[13,7,162973,7])]
private theorem row5_1_12_ok : testRow 5 2 row5_1_12=true := by decide +kernel
private def row5_1 : Row := row5_1_0++(row5_1_1++(row5_1_2++(row5_1_3++(row5_1_4++(row5_1_5++(row5_1_6++(row5_1_7++(row5_1_8++(row5_1_9++(row5_1_10++(row5_1_11++(row5_1_12))))))))))))
private theorem row5_1_ok : testRow 5 2 row5_1=true := joinRow row5_1_0_ok (joinRow row5_1_1_ok (joinRow row5_1_2_ok (joinRow row5_1_3_ok (joinRow row5_1_4_ok (joinRow row5_1_5_ok (joinRow row5_1_6_ok (joinRow row5_1_7_ok (joinRow row5_1_8_ok (joinRow row5_1_9_ok (joinRow row5_1_10_ok (joinRow row5_1_11_ok (row5_1_12_ok))))))))))))

private def row5_2_0 : Row := [(3,[390001,109,11,3,1789,179,3]),(5,[241,11,11]),(13,[51169,17,3,3]),(17,[137,3,23,3])]
private theorem row5_2_0_ok : testRow 5 4 row5_2_0=true := by decide +kernel
private def row5_2_1 : Row := [(29,[233,3,3]),(37,[3257,3,3]),(41,[2953,211,53,3,3]),(43,[18233,3,3])]
private theorem row5_2_1_ok : testRow 5 4 row5_2_1=true := by decide +kernel
private def row5_2_2 : Row := [(47,[90617,3,11,3]),(59,[1889,3,3]),(89,[2137,1069,107,3,3]),(107,[857,3,11,3])]
private theorem row5_2_2_ok : testRow 5 4 row5_2_2=true := by decide +kernel
private def row5_2_3 : Row := [(109,[464777,3,3]),(131,[386713,193357,11,11]),(137,[1097,3,3]),(173,[13841,3,3])]
private theorem row5_2_3_ok : testRow 5 4 row5_2_3=true := by decide +kernel
private def row5_2_4 : Row := [(179,[1433,3,239,3]),(181,[313,157,79,8689,79]),(239,[1913,3,11,3]),(251,[14057,3,3])]
private theorem row5_2_4_ok : testRow 5 4 row5_2_4=true := by decide +kernel
private def row5_2_5 : Row := [(269,[2153,3,359,3]),(283,[313,157,79,6793,79]),(311,[17417,3,2903,3]),(313,[313,313])]
private theorem row5_2_5_ok : testRow 5 4 row5_2_5=true := by decide +kernel
private def row5_2_6 : Row := [(347,[2777,3,463,29,3]),(349,[39089,3,1303,163,41,3]),(359,[347513,3,17,3]),(373,[98473,53,3,3])]
private theorem row5_2_6_ok : testRow 5 4 row5_2_6=true := by decide +kernel
private def row5_2_7 : Row := [(397,[63521,3,3]),(401,[51329,3,29,3]),(419,[170953,12211,43,11,3,71,3]),(431,[31033,59,3,263,3])]
private theorem row5_2_7_ok : testRow 5 4 row5_2_7=true := by decide +kernel
private def row5_2_8 : Row := [(433,[218233,5743,359,3,3]),(449,[3593,3,599,3]),(479,[3833,3,3]),(491,[310313,3,51719,3])]
private theorem row5_2_8_ok : testRow 5 4 row5_2_8=true := by decide +kernel
private def row5_2_9 : Row := [(509,[4073,7,97,7])]
private theorem row5_2_9_ok : testRow 5 4 row5_2_9=true := by decide +kernel
private def row5_2 : Row := row5_2_0++(row5_2_1++(row5_2_2++(row5_2_3++(row5_2_4++(row5_2_5++(row5_2_6++(row5_2_7++(row5_2_8++(row5_2_9)))))))))
private theorem row5_2_ok : testRow 5 4 row5_2=true := joinRow row5_2_0_ok (joinRow row5_2_1_ok (joinRow row5_2_2_ok (joinRow row5_2_3_ok (joinRow row5_2_4_ok (joinRow row5_2_5_ok (joinRow row5_2_6_ok (joinRow row5_2_7_ok (joinRow row5_2_8_ok (row5_2_9_ok)))))))))

private def row5_3_0 : Row := [(1,[17,3,3])]
private theorem row5_3_0_ok : testRow 5 8 row5_3_0=true := by decide +kernel
private def row5_3 : Row := row5_3_0
private theorem row5_3_ok : testRow 5 8 row5_3=true := row5_3_0_ok

private def row5_4_0 : Row := [(1,[2593,1297,11,3,59,3])]
private theorem row5_4_0_ok : testRow 5 16 row5_4_0=true := by decide +kernel
private def row5_4 : Row := row5_4_0
private theorem row5_4_ok : testRow 5 16 row5_4=true := row5_4_0_ok

private def row5_5_0 : Row := [(1,[641,3,107,3])]
private theorem row5_5_0_ok : testRow 5 32 row5_5_0=true := by decide +kernel
private def row5_5 : Row := row5_5_0
private theorem row5_5_ok : testRow 5 32 row5_5=true := row5_5_0_ok

private def row5_6_0 : Row := [(5,[769,11,3,17921,3]),(11,[769,11,3,14081,3]),(13,[769,11,3,3329,3]),(19,[769,11,3,99713,3])]
private theorem row5_6_0_ok : testRow 5 64 row5_6_0=true := by decide +kernel
private def row5_6_1 : Row := [(37,[769,11,3,127873,17,3]),(47,[769,11,3,60161,3]),(59,[769,11,3,551297,3])]
private theorem row5_6_1_ok : testRow 5 64 row5_6_1=true := by decide +kernel
private def row5_6 : Row := row5_6_0++(row5_6_1)
private theorem row5_6_ok : testRow 5 64 row5_6=true := joinRow row5_6_0_ok (row5_6_1_ok)

private def row5_7_0 : Row := [(1,[257,3,43,11,3])]
private theorem row5_7_0_ok : testRow 5 128 row5_7_0=true := by decide +kernel
private def row5_7 : Row := row5_7_0
private theorem row5_7_ok : testRow 5 128 row5_7=true := row5_7_0_ok

def five : List Row := [row5_0,row5_1,row5_2,row5_3,row5_4,row5_5,row5_6,row5_7]
theorem five_ok : certified 5 1 five=true := joinChecks row5_0_ok (joinChecks row5_1_ok (joinChecks row5_2_ok (joinChecks row5_3_ok (joinChecks row5_4_ok (joinChecks row5_5_ok (joinChecks row5_6_ok (joinChecks row5_7_ok (rfl))))))))

def period : ℕ := 106984347586779325235834402214132404969252325817757386847756960263345592704599376384618706372811109750032938874354563071028900853204501151184467922317182788145634571245060400387638455051530426101189648779674880
theorem two_aligned : aligned two period=true := by decide +kernel
theorem two_count : quota two period=25902586507085714984431453918399276066346018804027080528210816515252807778364402085239347811158683629306067600226120545036564608322241956167698723700274436173951287161270299949220156456067294847270549986950805 := by decide +kernel
theorem two_odd : oddQuota (two.head!) period=13467964093969296516385879570622745736020913699319147024260476638921173704846551797700608957487416276695933849645778624831471474607326029317020958791278600475926559348411025347468205580890406912000000000000000 := by decide +kernel
theorem five_aligned : aligned five period=true := by decide +kernel
theorem five_count : quota five period=25689815354524061105527632853364144177154841426691129523554869083192153681589680290640907346864876508543052710644823813924492657034123295708087872042270283534153115065856116983363043405045726078274404975912325 := by decide +kernel
theorem five_odd : oddQuota (five.head!) period=11889598123521428925866642333217420621917769928084943053227759520959958820850534452704211807952970212702879997314292583426950942690401157892282591199638923326057287208911486354914510110720000000000000000000000 := by decide +kernel
end SieveTable
#print axioms SieveTable.two_ok
#print axioms SieveTable.five_ok
