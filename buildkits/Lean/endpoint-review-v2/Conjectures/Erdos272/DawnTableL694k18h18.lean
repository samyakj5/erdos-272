module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 694 to 696, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL694k18h18 : Mid.Policy := ⟨694, 696, 8, 5, 9054, 101374, false⟩

private theorem gainL694k18h18 : WorstPoint.Gram.checkGain true 17 44253 694 3 = true := by
  decide +kernel

private theorem tollL694k18h18 : WorstPoint.hitToll policyL694k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL694k18h18_0 : entry false policyL694k18h18 18 18 254000 138890 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_1 : entry false policyL694k18h18 18 18 138890 117468 4 1493919 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_2 : entry false policyL694k18h18 18 18 117468 101294 4 1374147 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_3 : entry false policyL694k18h18 18 18 101294 90980 4 1276271 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_4 : entry false policyL694k18h18 18 18 90980 84920 4 1209717 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_5 : entry false policyL694k18h18 18 18 84920 81644 4 1168843 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_6 : entry false policyL694k18h18 18 18 81644 79271 4 1146139 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_7 : entry false policyL694k18h18 18 18 79271 77844 5 1129407 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_8 : entry false policyL694k18h18 18 18 77844 76873 5 1119223 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_9 : entry false policyL694k18h18 18 18 76873 76242 5 1112241 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_10 : entry false policyL694k18h18 18 18 76242 75862 5 1107681 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_11 : entry false policyL694k18h18 18 18 75862 75587 5 1104925 0 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_13 : entry false policyL694k18h18 18 18 75587 70901 5 1102925 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_14 : entry false policyL694k18h18 18 18 70901 67816 5 1068291 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_15 : entry false policyL694k18h18 18 18 67816 66070 5 1044863 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_16 : entry false policyL694k18h18 18 18 66070 65125 5 1031365 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_17 : entry false policyL694k18h18 18 18 65125 64189 5 1023987 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_18 : entry false policyL694k18h18 18 18 64189 63666 5 1016623 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_19 : entry false policyL694k18h18 18 18 63666 63337 5 1012487 0 82372 = true := by
  decide +kernel

private theorem partL694k18h18_21 : entry false policyL694k18h18 18 18 63337 60798 5 1009875 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_22 : entry false policyL694k18h18 18 18 60798 59283 5 989493 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_23 : entry false policyL694k18h18 18 18 59283 57967 4 977126 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_24 : entry false policyL694k18h18 18 18 57967 55565 4 966254 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_25 : entry false policyL694k18h18 18 18 55565 51319 4 946090 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_26 : entry false policyL694k18h18 18 18 51319 43549 4 909348 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_27 : entry false policyL694k18h18 18 18 43549 29199 4 837936 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_28 : entry false policyL694k18h18 18 18 29199 1482 4 686710 0 41186 = true := by
  decide +kernel

private theorem partL694k18h18_29 : entry false policyL694k18h18 18 18 1482 0 2 157188 0 41186 = true := by
  decide +kernel

private theorem chainL694k18h18_27 : ChainAt false policyL694k18h18 18 18 43549 0 41186 :=
  ChainAt.cons partL694k18h18_27 (ChainAt.cons partL694k18h18_28 (ChainAt.endAt partL694k18h18_29))

private theorem partL694k18h18_30 : entry false policyL694k18h18 18 18 63337 62440 5 1009875 41186 82372 = true := by
  decide +kernel

private theorem partL694k18h18_31 : entry false policyL694k18h18 18 18 62440 61914 5 1002721 41186 82372 = true := by
  decide +kernel

private theorem partL694k18h18_32 : entry false policyL694k18h18 18 18 61914 61552 5 998503 41186 82372 = true := by
  decide +kernel

private theorem partL694k18h18_34 : entry false policyL694k18h18 18 18 61552 59902 5 995589 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_35 : entry false policyL694k18h18 18 18 59902 58126 4 982196 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_36 : entry false policyL694k18h18 18 18 58126 54999 4 967574 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_37 : entry false policyL694k18h18 18 18 54999 49384 4 941276 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_38 : entry false policyL694k18h18 18 18 49384 39282 4 892102 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_39 : entry false policyL694k18h18 18 18 39282 20561 4 795988 41186 61779 = true := by
  decide +kernel

private theorem partL694k18h18_40 : entry false policyL694k18h18 18 18 20561 0 2 576766 41186 61779 = true := by
  decide +kernel

private theorem chainL694k18h18_36 : ChainAt false policyL694k18h18 18 18 58126 41186 61779 :=
  ChainAt.cons partL694k18h18_36 (ChainAt.cons partL694k18h18_37 (ChainAt.cons partL694k18h18_38 (ChainAt.cons partL694k18h18_39 (ChainAt.endAt partL694k18h18_40))))

private theorem partL694k18h18_41 : entry false policyL694k18h18 18 18 61552 60386 5 995589 61779 82372 = true := by
  decide +kernel

private theorem partL694k18h18_42 : entry false policyL694k18h18 18 18 60386 58826 4 986144 61779 82372 = true := by
  decide +kernel

private theorem partL694k18h18_43 : entry false policyL694k18h18 18 18 58826 56068 4 973364 61779 82372 = true := by
  decide +kernel

private theorem partL694k18h18_44 : entry false policyL694k18h18 18 18 56068 51181 4 950348 61779 82372 = true := by
  decide +kernel

private theorem partL694k18h18_45 : entry false policyL694k18h18 18 18 51181 42306 4 908130 61779 82372 = true := by
  decide +kernel

private theorem partL694k18h18_46 : entry false policyL694k18h18 18 18 42306 25780 4 825938 61779 82372 = true := by
  decide +kernel

private theorem chainL694k18h18_47 : ChainAt false policyL694k18h18 18 18 25780 61779 82372 :=
  ChainAt.close (by decide +kernel : min 82372 (Maple.exteriorCost 25780) < 61779)

private theorem chainL694k18h18_43 : ChainAt false policyL694k18h18 18 18 58826 61779 82372 :=
  ChainAt.cons partL694k18h18_43 (ChainAt.cons partL694k18h18_44 (ChainAt.cons partL694k18h18_45 (ChainAt.cons partL694k18h18_46 (chainL694k18h18_47))))

private theorem chainL694k18h18_33 : ChainAt false policyL694k18h18 18 18 61552 41186 82372 :=
  ChainAt.split (mid:=61779) (ChainAt.cons partL694k18h18_34 (ChainAt.cons partL694k18h18_35 (chainL694k18h18_36))) (ChainAt.cons partL694k18h18_41 (ChainAt.cons partL694k18h18_42 (chainL694k18h18_43)))

private theorem chainL694k18h18_20 : ChainAt false policyL694k18h18 18 18 63337 0 82372 :=
  ChainAt.split (mid:=41186) (ChainAt.cons partL694k18h18_21 (ChainAt.cons partL694k18h18_22 (ChainAt.cons partL694k18h18_23 (ChainAt.cons partL694k18h18_24 (ChainAt.cons partL694k18h18_25 (ChainAt.cons partL694k18h18_26 (chainL694k18h18_27))))))) (ChainAt.cons partL694k18h18_30 (ChainAt.cons partL694k18h18_31 (ChainAt.cons partL694k18h18_32 (chainL694k18h18_33))))

private theorem chainL694k18h18_13 : ChainAt false policyL694k18h18 18 18 75587 0 82372 :=
  ChainAt.cons partL694k18h18_13 (ChainAt.cons partL694k18h18_14 (ChainAt.cons partL694k18h18_15 (ChainAt.cons partL694k18h18_16 (ChainAt.cons partL694k18h18_17 (ChainAt.cons partL694k18h18_18 (ChainAt.cons partL694k18h18_19 (chainL694k18h18_20)))))))

private theorem partL694k18h18_48 : entry false policyL694k18h18 18 18 75587 73993 5 1102925 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_49 : entry false policyL694k18h18 18 18 73993 72852 5 1091269 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_50 : entry false policyL694k18h18 18 18 72852 71767 5 1082847 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_51 : entry false policyL694k18h18 18 18 71767 70765 5 1074777 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_52 : entry false policyL694k18h18 18 18 70765 69999 5 1067269 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_53 : entry false policyL694k18h18 18 18 69999 69436 5 1061495 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_54 : entry false policyL694k18h18 18 18 69436 68913 5 1057231 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_55 : entry false policyL694k18h18 18 18 68913 68473 5 1053253 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_56 : entry false policyL694k18h18 18 18 68473 68150 5 1049895 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_57 : entry false policyL694k18h18 18 18 68150 67894 5 1047425 82372 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_59 : entry false policyL694k18h18 18 18 67894 65908 5 1045461 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_60 : entry false policyL694k18h18 18 18 65908 64421 5 1030105 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_61 : entry false policyL694k18h18 18 18 64421 63381 5 1018453 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_62 : entry false policyL694k18h18 18 18 63381 62639 5 1010225 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_63 : entry false policyL694k18h18 18 18 62639 62149 5 1004313 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_64 : entry false policyL694k18h18 18 18 62149 61799 5 1000391 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_65 : entry false policyL694k18h18 18 18 61799 61550 5 997579 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_66 : entry false policyL694k18h18 18 18 61550 61160 4 995572 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_67 : entry false policyL694k18h18 18 18 61160 60481 4 992422 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_68 : entry false policyL694k18h18 18 18 60481 59271 4 986916 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_69 : entry false policyL694k18h18 18 18 59271 57069 4 977026 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_70 : entry false policyL694k18h18 18 18 57069 53076 4 958766 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_71 : entry false policyL694k18h18 18 18 53076 45721 4 924730 82372 114447 = true := by
  decide +kernel

private theorem partL694k18h18_72 : entry false policyL694k18h18 18 18 45721 30818 4 858500 82372 114447 = true := by
  decide +kernel

private theorem chainL694k18h18_73 : ChainAt false policyL694k18h18 18 18 30818 82372 114447 :=
  ChainAt.close (by decide +kernel : min 114447 (Maple.exteriorCost 30818) < 82372)

private theorem chainL694k18h18_62 : ChainAt false policyL694k18h18 18 18 63381 82372 114447 :=
  ChainAt.cons partL694k18h18_62 (ChainAt.cons partL694k18h18_63 (ChainAt.cons partL694k18h18_64 (ChainAt.cons partL694k18h18_65 (ChainAt.cons partL694k18h18_66 (ChainAt.cons partL694k18h18_67 (ChainAt.cons partL694k18h18_68 (ChainAt.cons partL694k18h18_69 (ChainAt.cons partL694k18h18_70 (ChainAt.cons partL694k18h18_71 (ChainAt.cons partL694k18h18_72 (chainL694k18h18_73)))))))))))

private theorem partL694k18h18_74 : entry false policyL694k18h18 18 18 67894 65499 5 1045461 114447 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_75 : entry false policyL694k18h18 18 18 65499 63010 5 1026913 114447 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_76 : entry false policyL694k18h18 18 18 63010 60337 5 1007273 114447 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_77 : entry false policyL694k18h18 18 18 60337 56186 4 985744 114447 1000000 = true := by
  decide +kernel

private theorem partL694k18h18_78 : entry false policyL694k18h18 18 18 56186 47453 4 951344 114447 1000000 = true := by
  decide +kernel

private theorem chainL694k18h18_79 : ChainAt false policyL694k18h18 18 18 47453 114447 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47453) < 114447)

private theorem chainL694k18h18_77 : ChainAt false policyL694k18h18 18 18 60337 114447 1000000 :=
  ChainAt.cons partL694k18h18_77 (ChainAt.cons partL694k18h18_78 (chainL694k18h18_79))

private theorem chainL694k18h18_58 : ChainAt false policyL694k18h18 18 18 67894 82372 1000000 :=
  ChainAt.split (mid:=114447) (ChainAt.cons partL694k18h18_59 (ChainAt.cons partL694k18h18_60 (ChainAt.cons partL694k18h18_61 (chainL694k18h18_62)))) (ChainAt.cons partL694k18h18_74 (ChainAt.cons partL694k18h18_75 (ChainAt.cons partL694k18h18_76 (chainL694k18h18_77))))

private theorem chainL694k18h18_48 : ChainAt false policyL694k18h18 18 18 75587 82372 1000000 :=
  ChainAt.cons partL694k18h18_48 (ChainAt.cons partL694k18h18_49 (ChainAt.cons partL694k18h18_50 (ChainAt.cons partL694k18h18_51 (ChainAt.cons partL694k18h18_52 (ChainAt.cons partL694k18h18_53 (ChainAt.cons partL694k18h18_54 (ChainAt.cons partL694k18h18_55 (ChainAt.cons partL694k18h18_56 (ChainAt.cons partL694k18h18_57 (chainL694k18h18_58))))))))))

private theorem chainL694k18h18_12 : ChainAt false policyL694k18h18 18 18 75587 0 1000000 :=
  ChainAt.split (mid:=82372) (chainL694k18h18_13) (chainL694k18h18_48)

private theorem coverL694k18h18 : Covers false policyL694k18h18 18 18 :=
  ChainAt.cons partL694k18h18_0 (ChainAt.cons partL694k18h18_1 (ChainAt.cons partL694k18h18_2 (ChainAt.cons partL694k18h18_3 (ChainAt.cons partL694k18h18_4 (ChainAt.cons partL694k18h18_5 (ChainAt.cons partL694k18h18_6 (ChainAt.cons partL694k18h18_7 (ChainAt.cons partL694k18h18_8 (ChainAt.cons partL694k18h18_9 (ChainAt.cons partL694k18h18_10 (ChainAt.cons partL694k18h18_11 (chainL694k18h18_12))))))))))))

theorem rangeL694k18h18 : Section 694 696 18 18 :=
  section_of (p:=9054) (u:=101374) (P:=44253) coverL694k18h18 tollL694k18h18 gainL694k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
