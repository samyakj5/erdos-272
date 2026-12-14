module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 694 to 696, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP694k19h19 : Mid.Policy := ⟨694, 696, 8, 5, 9507, 99024, false⟩

private theorem gainP694k19h19 : WorstPoint.Gram.checkGain false 19 41459 694 3 = true := by
  decide +kernel

private theorem tollP694k19h19 : WorstPoint.hitToll policyP694k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP694k19h19_0 : entry false policyP694k19h19 19 19 254000 147432 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_1 : entry false policyP694k19h19 19 19 147432 124104 4 1539077 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_2 : entry false policyP694k19h19 19 19 124104 110130 5 1412337 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_3 : entry false policyP694k19h19 19 19 110130 99376 5 1330635 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_4 : entry false policyP694k19h19 19 19 99376 92458 5 1264161 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_5 : entry false policyP694k19h19 19 19 92458 88292 5 1219479 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_6 : entry false policyP694k19h19 19 19 88292 85442 5 1191761 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_7 : entry false policyP694k19h19 19 19 85442 83776 5 1172421 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_8 : entry false policyP694k19h19 19 19 83776 82645 5 1160965 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_9 : entry false policyP694k19h19 19 19 82645 81942 5 1153123 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_10 : entry false policyP694k19h19 19 19 81942 81341 5 1148223 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_11 : entry false policyP694k19h19 19 19 81341 81045 5 1144015 0 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_13 : entry false policyP694k19h19 19 19 81045 76322 5 1141939 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_14 : entry false policyP694k19h19 19 19 76322 73888 5 1108259 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_15 : entry false policyP694k19h19 19 19 73888 72461 5 1090495 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_16 : entry false policyP694k19h19 19 19 72461 71721 5 1079945 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_17 : entry false policyP694k19h19 19 19 71721 71308 5 1074433 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_18 : entry false policyP694k19h19 19 19 71308 70955 5 1071345 0 88959 = true := by
  decide +kernel

private theorem partP694k19h19_20 : entry false policyP694k19h19 19 19 70955 68315 5 1068697 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_21 : entry false policyP694k19h19 19 19 68315 65424 4 1048686 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_22 : entry false policyP694k19h19 19 19 65424 60810 4 1026326 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_23 : entry false policyP694k19h19 19 19 60810 53420 4 989588 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_24 : entry false policyP694k19h19 19 19 53420 41398 4 927712 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_25 : entry false policyP694k19h19 19 19 41398 21548 4 817060 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_26 : entry false policyP694k19h19 19 19 21548 0 3 590370 0 44479 = true := by
  decide +kernel

private theorem partP694k19h19_27 : entry false policyP694k19h19 19 19 70955 70160 5 1068697 44479 88959 = true := by
  decide +kernel

private theorem partP694k19h19_28 : entry false policyP694k19h19 19 19 70160 69777 5 1062711 44479 88959 = true := by
  decide +kernel

private theorem partP694k19h19_30 : entry false policyP694k19h19 19 19 69777 68100 5 1059815 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_31 : entry false policyP694k19h19 19 19 68100 65784 4 1047040 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_32 : entry false policyP694k19h19 19 19 65784 62118 4 1029136 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_33 : entry false policyP694k19h19 19 19 62118 56312 4 1000140 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_34 : entry false policyP694k19h19 19 19 56312 47021 4 952406 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_35 : entry false policyP694k19h19 19 19 47021 31834 4 870574 44479 66719 = true := by
  decide +kernel

private theorem partP694k19h19_36 : entry false policyP694k19h19 19 19 31834 5698 4 716884 44479 66719 = true := by
  decide +kernel

private theorem chainP694k19h19_37 : ChainAt false policyP694k19h19 19 19 5698 44479 66719 :=
  ChainAt.close (by decide +kernel : min 66719 (Maple.exteriorCost 5698) < 44479)

private theorem chainP694k19h19_34 : ChainAt false policyP694k19h19 19 19 56312 44479 66719 :=
  ChainAt.cons partP694k19h19_34 (ChainAt.cons partP694k19h19_35 (ChainAt.cons partP694k19h19_36 (chainP694k19h19_37)))

private theorem partP694k19h19_38 : entry false policyP694k19h19 19 19 69777 68723 5 1059815 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_39 : entry false policyP694k19h19 19 19 68723 67594 4 1051804 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_40 : entry false policyP694k19h19 19 19 67594 65852 4 1043154 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_41 : entry false policyP694k19h19 19 19 65852 63084 4 1029666 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_42 : entry false policyP694k19h19 19 19 63084 58737 4 1007862 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_43 : entry false policyP694k19h19 19 19 58737 51858 4 972630 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_44 : entry false policyP694k19h19 19 19 51858 40792 4 914096 66719 88959 = true := by
  decide +kernel

private theorem partP694k19h19_45 : entry false policyP694k19h19 19 19 40792 21681 4 811082 66719 88959 = true := by
  decide +kernel

private theorem chainP694k19h19_46 : ChainAt false policyP694k19h19 19 19 21681 66719 88959 :=
  ChainAt.close (by decide +kernel : min 88959 (Maple.exteriorCost 21681) < 66719)

private theorem chainP694k19h19_42 : ChainAt false policyP694k19h19 19 19 63084 66719 88959 :=
  ChainAt.cons partP694k19h19_42 (ChainAt.cons partP694k19h19_43 (ChainAt.cons partP694k19h19_44 (ChainAt.cons partP694k19h19_45 (chainP694k19h19_46))))

private theorem chainP694k19h19_29 : ChainAt false policyP694k19h19 19 19 69777 44479 88959 :=
  ChainAt.split (mid:=66719) (ChainAt.cons partP694k19h19_30 (ChainAt.cons partP694k19h19_31 (ChainAt.cons partP694k19h19_32 (ChainAt.cons partP694k19h19_33 (chainP694k19h19_34))))) (ChainAt.cons partP694k19h19_38 (ChainAt.cons partP694k19h19_39 (ChainAt.cons partP694k19h19_40 (ChainAt.cons partP694k19h19_41 (chainP694k19h19_42)))))

private theorem chainP694k19h19_19 : ChainAt false policyP694k19h19 19 19 70955 0 88959 :=
  ChainAt.split (mid:=44479) (ChainAt.cons partP694k19h19_20 (ChainAt.cons partP694k19h19_21 (ChainAt.cons partP694k19h19_22 (ChainAt.cons partP694k19h19_23 (ChainAt.cons partP694k19h19_24 (ChainAt.cons partP694k19h19_25 (ChainAt.endAt partP694k19h19_26))))))) (ChainAt.cons partP694k19h19_27 (ChainAt.cons partP694k19h19_28 (chainP694k19h19_29)))

private theorem chainP694k19h19_13 : ChainAt false policyP694k19h19 19 19 81045 0 88959 :=
  ChainAt.cons partP694k19h19_13 (ChainAt.cons partP694k19h19_14 (ChainAt.cons partP694k19h19_15 (ChainAt.cons partP694k19h19_16 (ChainAt.cons partP694k19h19_17 (ChainAt.cons partP694k19h19_18 (chainP694k19h19_19))))))

private theorem partP694k19h19_47 : entry false policyP694k19h19 19 19 81045 79662 5 1141939 88959 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_48 : entry false policyP694k19h19 19 19 79662 78838 5 1132181 88959 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_49 : entry false policyP694k19h19 19 19 78838 78323 5 1126327 88959 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_50 : entry false policyP694k19h19 19 19 78323 77882 5 1122651 88959 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_51 : entry false policyP694k19h19 19 19 77882 77619 5 1119495 88959 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_53 : entry false policyP694k19h19 19 19 77619 75387 5 1117609 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_54 : entry false policyP694k19h19 19 19 75387 73968 5 1101469 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_55 : entry false policyP694k19h19 19 19 73968 72987 5 1091085 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_56 : entry false policyP694k19h19 19 19 72987 72444 5 1083847 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_57 : entry false policyP694k19h19 19 19 72444 72093 5 1079819 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_58 : entry false policyP694k19h19 19 19 72093 71860 5 1077207 88959 129292 = true := by
  decide +kernel

private theorem partP694k19h19_60 : entry false policyP694k19h19 19 19 71860 70279 5 1075471 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_61 : entry false policyP694k19h19 19 19 70279 69274 5 1063609 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_62 : entry false policyP694k19h19 19 19 69274 68605 5 1056001 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_63 : entry false policyP694k19h19 19 19 68605 67951 4 1050904 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_64 : entry false policyP694k19h19 19 19 67951 66935 4 1045898 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_65 : entry false policyP694k19h19 19 19 66935 65359 4 1038072 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_66 : entry false policyP694k19h19 19 19 65359 62851 4 1025818 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_67 : entry false policyP694k19h19 19 19 62851 58893 4 1006006 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_68 : entry false policyP694k19h19 19 19 58893 52539 4 973916 88959 109125 = true := by
  decide +kernel

private theorem partP694k19h19_69 : entry false policyP694k19h19 19 19 52539 42105 4 920056 88959 109125 = true := by
  decide +kernel

private theorem chainP694k19h19_70 : ChainAt false policyP694k19h19 19 19 42105 88959 109125 :=
  ChainAt.close (by decide +kernel : min 109125 (Maple.exteriorCost 42105) < 88959)

private theorem chainP694k19h19_61 : ChainAt false policyP694k19h19 19 19 70279 88959 109125 :=
  ChainAt.cons partP694k19h19_61 (ChainAt.cons partP694k19h19_62 (ChainAt.cons partP694k19h19_63 (ChainAt.cons partP694k19h19_64 (ChainAt.cons partP694k19h19_65 (ChainAt.cons partP694k19h19_66 (ChainAt.cons partP694k19h19_67 (ChainAt.cons partP694k19h19_68 (ChainAt.cons partP694k19h19_69 (chainP694k19h19_70)))))))))

private theorem partP694k19h19_71 : entry false policyP694k19h19 19 19 71860 70479 5 1075471 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_72 : entry false policyP694k19h19 19 19 70479 69421 5 1065117 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_73 : entry false policyP694k19h19 19 19 69421 68735 5 1057117 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_74 : entry false policyP694k19h19 19 19 68735 68044 5 1051897 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_75 : entry false policyP694k19h19 19 19 68044 67373 4 1046610 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_76 : entry false policyP694k19h19 19 19 67373 66363 4 1041454 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_77 : entry false policyP694k19h19 19 19 66363 64711 4 1033642 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_78 : entry false policyP694k19h19 19 19 64711 62081 4 1020736 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_79 : entry false policyP694k19h19 19 19 62081 57813 4 999844 109125 129292 = true := by
  decide +kernel

private theorem partP694k19h19_80 : entry false policyP694k19h19 19 19 57813 50156 4 964974 109125 129292 = true := by
  decide +kernel

private theorem chainP694k19h19_81 : ChainAt false policyP694k19h19 19 19 50156 109125 129292 :=
  ChainAt.close (by decide +kernel : min 129292 (Maple.exteriorCost 50156) < 109125)

private theorem chainP694k19h19_72 : ChainAt false policyP694k19h19 19 19 70479 109125 129292 :=
  ChainAt.cons partP694k19h19_72 (ChainAt.cons partP694k19h19_73 (ChainAt.cons partP694k19h19_74 (ChainAt.cons partP694k19h19_75 (ChainAt.cons partP694k19h19_76 (ChainAt.cons partP694k19h19_77 (ChainAt.cons partP694k19h19_78 (ChainAt.cons partP694k19h19_79 (ChainAt.cons partP694k19h19_80 (chainP694k19h19_81)))))))))

private theorem chainP694k19h19_59 : ChainAt false policyP694k19h19 19 19 71860 88959 129292 :=
  ChainAt.split (mid:=109125) (ChainAt.cons partP694k19h19_60 (chainP694k19h19_61)) (ChainAt.cons partP694k19h19_71 (chainP694k19h19_72))

private theorem partP694k19h19_82 : entry false policyP694k19h19 19 19 77619 75578 5 1117609 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_83 : entry false policyP694k19h19 19 19 75578 73694 5 1102861 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_84 : entry false policyP694k19h19 19 19 73694 71970 5 1089067 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_85 : entry false policyP694k19h19 19 19 71970 70463 5 1076291 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_86 : entry false policyP694k19h19 19 19 70463 68933 5 1064997 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_87 : entry false policyP694k19h19 19 19 68933 67286 5 1053405 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_88 : entry false policyP694k19h19 19 19 67286 65628 4 1040782 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_89 : entry false policyP694k19h19 19 19 65628 62450 4 1027920 129292 1000000 = true := by
  decide +kernel

private theorem partP694k19h19_90 : entry false policyP694k19h19 19 19 62450 56325 4 1002800 129292 1000000 = true := by
  decide +kernel

private theorem chainP694k19h19_91 : ChainAt false policyP694k19h19 19 19 56325 129292 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56325) < 129292)

private theorem chainP694k19h19_90 : ChainAt false policyP694k19h19 19 19 62450 129292 1000000 :=
  ChainAt.cons partP694k19h19_90 (chainP694k19h19_91)

private theorem chainP694k19h19_52 : ChainAt false policyP694k19h19 19 19 77619 88959 1000000 :=
  ChainAt.split (mid:=129292) (ChainAt.cons partP694k19h19_53 (ChainAt.cons partP694k19h19_54 (ChainAt.cons partP694k19h19_55 (ChainAt.cons partP694k19h19_56 (ChainAt.cons partP694k19h19_57 (ChainAt.cons partP694k19h19_58 (chainP694k19h19_59))))))) (ChainAt.cons partP694k19h19_82 (ChainAt.cons partP694k19h19_83 (ChainAt.cons partP694k19h19_84 (ChainAt.cons partP694k19h19_85 (ChainAt.cons partP694k19h19_86 (ChainAt.cons partP694k19h19_87 (ChainAt.cons partP694k19h19_88 (ChainAt.cons partP694k19h19_89 (chainP694k19h19_90)))))))))

private theorem chainP694k19h19_47 : ChainAt false policyP694k19h19 19 19 81045 88959 1000000 :=
  ChainAt.cons partP694k19h19_47 (ChainAt.cons partP694k19h19_48 (ChainAt.cons partP694k19h19_49 (ChainAt.cons partP694k19h19_50 (ChainAt.cons partP694k19h19_51 (chainP694k19h19_52)))))

private theorem chainP694k19h19_12 : ChainAt false policyP694k19h19 19 19 81045 0 1000000 :=
  ChainAt.split (mid:=88959) (chainP694k19h19_13) (chainP694k19h19_47)

private theorem coverP694k19h19 : Covers false policyP694k19h19 19 19 :=
  ChainAt.cons partP694k19h19_0 (ChainAt.cons partP694k19h19_1 (ChainAt.cons partP694k19h19_2 (ChainAt.cons partP694k19h19_3 (ChainAt.cons partP694k19h19_4 (ChainAt.cons partP694k19h19_5 (ChainAt.cons partP694k19h19_6 (ChainAt.cons partP694k19h19_7 (ChainAt.cons partP694k19h19_8 (ChainAt.cons partP694k19h19_9 (ChainAt.cons partP694k19h19_10 (ChainAt.cons partP694k19h19_11 (chainP694k19h19_12))))))))))))

theorem rangeP694k19h19 : Section false 694 696 19 19 :=
  section_of (p:=9507) (u:=99024) (P:=41459) coverP694k19h19 tollP694k19h19 gainP694k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
