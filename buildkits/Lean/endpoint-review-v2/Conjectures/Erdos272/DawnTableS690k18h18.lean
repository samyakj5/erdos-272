module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 714, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k18h18 : Mid.Policy := ⟨690, 714, 8, 5, 9678, 100394, false⟩

private theorem gainS690k18h18 : WorstPoint.Gram.checkGain true 18 46310 690 25 = true := by
  decide +kernel

private theorem tollS690k18h18 : WorstPoint.hitToll policyS690k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k18h18_0 : entry true policyS690k18h18 18 18 254000 143004 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_1 : entry true policyS690k18h18 18 18 143004 122628 4 1515837 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_2 : entry true policyS690k18h18 18 18 122628 109006 4 1403933 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_3 : entry true policyS690k18h18 18 18 109006 98959 5 1323845 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_4 : entry true policyS690k18h18 18 18 98959 92477 5 1261511 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_5 : entry true policyS690k18h18 18 18 92477 88535 5 1219603 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_6 : entry true policyS690k18h18 18 18 88535 85853 5 1193395 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_7 : entry true policyS690k18h18 18 18 85853 83903 5 1175229 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_8 : entry true policyS690k18h18 18 18 83903 82761 5 1161843 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_9 : entry true policyS690k18h18 18 18 82761 82078 5 1153931 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_10 : entry true policyS690k18h18 18 18 82078 81467 5 1149173 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_11 : entry true policyS690k18h18 18 18 81467 81060 5 1144899 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_12 : entry true policyS690k18h18 18 18 81060 80818 5 1142043 0 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_14 : entry true policyS690k18h18 18 18 80818 75946 5 1140343 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_15 : entry true policyS690k18h18 18 18 75946 73378 5 1105535 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_16 : entry true policyS690k18h18 18 18 73378 71865 5 1086737 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_17 : entry true policyS690k18h18 18 18 71865 71022 5 1075507 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_18 : entry true policyS690k18h18 18 18 71022 70515 5 1069201 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_19 : entry true policyS690k18h18 18 18 70515 70229 5 1065389 0 88683 = true := by
  decide +kernel

private theorem partS690k18h18_21 : entry true policyS690k18h18 18 18 70229 67601 5 1063233 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_22 : entry true policyS690k18h18 18 18 67601 65817 4 1043208 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_23 : entry true policyS690k18h18 18 18 65817 62973 4 1029394 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_24 : entry true policyS690k18h18 18 18 62973 58343 4 1006978 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_25 : entry true policyS690k18h18 18 18 58343 50677 4 969372 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_26 : entry true policyS690k18h18 18 18 50677 37890 4 903664 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_27 : entry true policyS690k18h18 18 18 37890 15978 4 781816 0 44341 = true := by
  decide +kernel

private theorem partS690k18h18_28 : entry true policyS690k18h18 18 18 15978 0 2 508818 0 44341 = true := by
  decide +kernel

private theorem chainS690k18h18_27 : ChainAt true policyS690k18h18 18 18 37890 0 44341 :=
  ChainAt.cons partS690k18h18_27 (ChainAt.endAt partS690k18h18_28)

private theorem partS690k18h18_29 : entry true policyS690k18h18 18 18 70229 69554 5 1063233 44341 88683 = true := by
  decide +kernel

private theorem partS690k18h18_30 : entry true policyS690k18h18 18 18 69554 69067 5 1058125 44341 88683 = true := by
  decide +kernel

private theorem partS690k18h18_31 : entry true policyS690k18h18 18 18 69067 68799 5 1054427 44341 88683 = true := by
  decide +kernel

private theorem partS690k18h18_33 : entry true policyS690k18h18 18 18 68799 67136 5 1052385 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_34 : entry true policyS690k18h18 18 18 67136 65644 4 1039626 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_35 : entry true policyS690k18h18 18 18 65644 63257 4 1028044 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_36 : entry true policyS690k18h18 18 18 63257 59361 4 1009238 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_37 : entry true policyS690k18h18 18 18 59361 53016 4 977766 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_38 : entry true policyS690k18h18 18 18 53016 42569 4 924210 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_39 : entry true policyS690k18h18 18 18 42569 24964 4 828492 44341 66512 = true := by
  decide +kernel

private theorem partS690k18h18_40 : entry true policyS690k18h18 18 18 24964 0 3 635202 44341 66512 = true := by
  decide +kernel

private theorem chainS690k18h18_35 : ChainAt true policyS690k18h18 18 18 65644 44341 66512 :=
  ChainAt.cons partS690k18h18_35 (ChainAt.cons partS690k18h18_36 (ChainAt.cons partS690k18h18_37 (ChainAt.cons partS690k18h18_38 (ChainAt.cons partS690k18h18_39 (ChainAt.endAt partS690k18h18_40)))))

private theorem partS690k18h18_41 : entry true policyS690k18h18 18 18 68799 67776 5 1052385 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_42 : entry true policyS690k18h18 18 18 67776 67102 5 1044555 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_43 : entry true policyS690k18h18 18 18 67102 66264 4 1039364 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_44 : entry true policyS690k18h18 18 18 66264 64942 4 1032872 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_45 : entry true policyS690k18h18 18 18 64942 62809 4 1022550 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_46 : entry true policyS690k18h18 18 18 62809 59373 4 1005670 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_47 : entry true policyS690k18h18 18 18 59373 53796 4 977864 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_48 : entry true policyS690k18h18 18 18 53796 44581 4 930960 66512 88683 = true := by
  decide +kernel

private theorem partS690k18h18_49 : entry true policyS690k18h18 18 18 44581 29009 4 847770 66512 88683 = true := by
  decide +kernel

private theorem chainS690k18h18_50 : ChainAt true policyS690k18h18 18 18 29009 66512 88683 :=
  ChainAt.close (by decide +kernel : min 88683 (Maple.exteriorCost 29009) < 66512)

private theorem chainS690k18h18_43 : ChainAt true policyS690k18h18 18 18 67102 66512 88683 :=
  ChainAt.cons partS690k18h18_43 (ChainAt.cons partS690k18h18_44 (ChainAt.cons partS690k18h18_45 (ChainAt.cons partS690k18h18_46 (ChainAt.cons partS690k18h18_47 (ChainAt.cons partS690k18h18_48 (ChainAt.cons partS690k18h18_49 (chainS690k18h18_50)))))))

private theorem chainS690k18h18_32 : ChainAt true policyS690k18h18 18 18 68799 44341 88683 :=
  ChainAt.split (mid:=66512) (ChainAt.cons partS690k18h18_33 (ChainAt.cons partS690k18h18_34 (chainS690k18h18_35))) (ChainAt.cons partS690k18h18_41 (ChainAt.cons partS690k18h18_42 (chainS690k18h18_43)))

private theorem chainS690k18h18_20 : ChainAt true policyS690k18h18 18 18 70229 0 88683 :=
  ChainAt.split (mid:=44341) (ChainAt.cons partS690k18h18_21 (ChainAt.cons partS690k18h18_22 (ChainAt.cons partS690k18h18_23 (ChainAt.cons partS690k18h18_24 (ChainAt.cons partS690k18h18_25 (ChainAt.cons partS690k18h18_26 (chainS690k18h18_27))))))) (ChainAt.cons partS690k18h18_29 (ChainAt.cons partS690k18h18_30 (ChainAt.cons partS690k18h18_31 (chainS690k18h18_32))))

private theorem partS690k18h18_51 : entry true policyS690k18h18 18 18 80818 79404 5 1140343 88683 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_52 : entry true policyS690k18h18 18 18 79404 78348 5 1130351 88683 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_53 : entry true policyS690k18h18 18 18 78348 77671 5 1122831 88683 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_54 : entry true policyS690k18h18 18 18 77671 77255 5 1117983 88683 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_55 : entry true policyS690k18h18 18 18 77255 76999 5 1114993 88683 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_57 : entry true policyS690k18h18 18 18 76999 74740 5 1113149 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_58 : entry true policyS690k18h18 18 18 74740 73199 5 1096747 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_59 : entry true policyS690k18h18 18 18 73199 72281 5 1085415 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_60 : entry true policyS690k18h18 18 18 72281 71735 5 1078607 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_61 : entry true policyS690k18h18 18 18 71735 71320 5 1074537 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_62 : entry true policyS690k18h18 18 18 71320 71097 5 1071435 88683 128408 = true := by
  decide +kernel

private theorem partS690k18h18_64 : entry true policyS690k18h18 18 18 71097 69547 5 1069763 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_65 : entry true policyS690k18h18 18 18 69547 68436 5 1058073 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_66 : entry true policyS690k18h18 18 18 68436 67732 5 1049613 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_67 : entry true policyS690k18h18 18 18 67732 67252 5 1044217 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_68 : entry true policyS690k18h18 18 18 67252 66785 5 1040521 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_69 : entry true policyS690k18h18 18 18 66785 66107 4 1036912 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_70 : entry true policyS690k18h18 18 18 66107 65038 4 1031652 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_71 : entry true policyS690k18h18 18 18 65038 63278 4 1023302 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_72 : entry true policyS690k18h18 18 18 63278 60424 4 1009406 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_73 : entry true policyS690k18h18 18 18 60424 55767 4 986452 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_74 : entry true policyS690k18h18 18 18 55767 48052 4 947802 88683 108545 = true := by
  decide +kernel

private theorem partS690k18h18_75 : entry true policyS690k18h18 18 18 48052 34011 4 880032 88683 108545 = true := by
  decide +kernel

private theorem chainS690k18h18_76 : ChainAt true policyS690k18h18 18 18 34011 88683 108545 :=
  ChainAt.close (by decide +kernel : min 108545 (Maple.exteriorCost 34011) < 88683)

private theorem chainS690k18h18_64 : ChainAt true policyS690k18h18 18 18 71097 88683 108545 :=
  ChainAt.cons partS690k18h18_64 (ChainAt.cons partS690k18h18_65 (ChainAt.cons partS690k18h18_66 (ChainAt.cons partS690k18h18_67 (ChainAt.cons partS690k18h18_68 (ChainAt.cons partS690k18h18_69 (ChainAt.cons partS690k18h18_70 (ChainAt.cons partS690k18h18_71 (ChainAt.cons partS690k18h18_72 (ChainAt.cons partS690k18h18_73 (ChainAt.cons partS690k18h18_74 (ChainAt.cons partS690k18h18_75 (chainS690k18h18_76))))))))))))

private theorem partS690k18h18_77 : entry true policyS690k18h18 18 18 71097 69651 5 1069763 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_78 : entry true policyS690k18h18 18 18 69651 68437 5 1058861 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_79 : entry true policyS690k18h18 18 18 68437 67648 5 1049621 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_80 : entry true policyS690k18h18 18 18 67648 67070 5 1043571 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_81 : entry true policyS690k18h18 18 18 67070 66453 5 1039117 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_82 : entry true policyS690k18h18 18 18 66453 65662 4 1034340 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_83 : entry true policyS690k18h18 18 18 65662 64406 4 1028184 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_84 : entry true policyS690k18h18 18 18 64406 62293 4 1018334 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_85 : entry true policyS690k18h18 18 18 62293 58758 4 1001544 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_86 : entry true policyS690k18h18 18 18 58758 52458 4 972802 108545 128408 = true := by
  decide +kernel

private theorem partS690k18h18_87 : entry true policyS690k18h18 18 18 52458 39540 4 919350 108545 128408 = true := by
  decide +kernel

private theorem chainS690k18h18_88 : ChainAt true policyS690k18h18 18 18 39540 108545 128408 :=
  ChainAt.close (by decide +kernel : min 128408 (Maple.exteriorCost 39540) < 108545)

private theorem chainS690k18h18_77 : ChainAt true policyS690k18h18 18 18 71097 108545 128408 :=
  ChainAt.cons partS690k18h18_77 (ChainAt.cons partS690k18h18_78 (ChainAt.cons partS690k18h18_79 (ChainAt.cons partS690k18h18_80 (ChainAt.cons partS690k18h18_81 (ChainAt.cons partS690k18h18_82 (ChainAt.cons partS690k18h18_83 (ChainAt.cons partS690k18h18_84 (ChainAt.cons partS690k18h18_85 (ChainAt.cons partS690k18h18_86 (ChainAt.cons partS690k18h18_87 (chainS690k18h18_88)))))))))))

private theorem chainS690k18h18_63 : ChainAt true policyS690k18h18 18 18 71097 88683 128408 :=
  ChainAt.split (mid:=108545) (chainS690k18h18_64) (chainS690k18h18_77)

private theorem partS690k18h18_89 : entry true policyS690k18h18 18 18 76999 74952 5 1113149 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_90 : entry true policyS690k18h18 18 18 74952 73001 5 1098297 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_91 : entry true policyS690k18h18 18 18 73001 71246 5 1083949 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_92 : entry true policyS690k18h18 18 18 71246 69584 5 1070879 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_93 : entry true policyS690k18h18 18 18 69584 67768 5 1058353 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_94 : entry true policyS690k18h18 18 18 67768 66044 5 1044493 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_95 : entry true policyS690k18h18 18 18 66044 63951 5 1031163 128408 1000000 = true := by
  decide +kernel

private theorem partS690k18h18_96 : entry true policyS690k18h18 18 18 63951 59897 4 1014742 128408 1000000 = true := by
  decide +kernel

private theorem chainS690k18h18_97 : ChainAt true policyS690k18h18 18 18 59897 128408 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 59897) < 128408)

private theorem chainS690k18h18_96 : ChainAt true policyS690k18h18 18 18 63951 128408 1000000 :=
  ChainAt.cons partS690k18h18_96 (chainS690k18h18_97)

private theorem chainS690k18h18_56 : ChainAt true policyS690k18h18 18 18 76999 88683 1000000 :=
  ChainAt.split (mid:=128408) (ChainAt.cons partS690k18h18_57 (ChainAt.cons partS690k18h18_58 (ChainAt.cons partS690k18h18_59 (ChainAt.cons partS690k18h18_60 (ChainAt.cons partS690k18h18_61 (ChainAt.cons partS690k18h18_62 (chainS690k18h18_63))))))) (ChainAt.cons partS690k18h18_89 (ChainAt.cons partS690k18h18_90 (ChainAt.cons partS690k18h18_91 (ChainAt.cons partS690k18h18_92 (ChainAt.cons partS690k18h18_93 (ChainAt.cons partS690k18h18_94 (ChainAt.cons partS690k18h18_95 (chainS690k18h18_96))))))))

private theorem chainS690k18h18_13 : ChainAt true policyS690k18h18 18 18 80818 0 1000000 :=
  ChainAt.split (mid:=88683) (ChainAt.cons partS690k18h18_14 (ChainAt.cons partS690k18h18_15 (ChainAt.cons partS690k18h18_16 (ChainAt.cons partS690k18h18_17 (ChainAt.cons partS690k18h18_18 (ChainAt.cons partS690k18h18_19 (chainS690k18h18_20))))))) (ChainAt.cons partS690k18h18_51 (ChainAt.cons partS690k18h18_52 (ChainAt.cons partS690k18h18_53 (ChainAt.cons partS690k18h18_54 (ChainAt.cons partS690k18h18_55 (chainS690k18h18_56))))))

private theorem coverS690k18h18 : Covers true policyS690k18h18 18 18 :=
  ChainAt.cons partS690k18h18_0 (ChainAt.cons partS690k18h18_1 (ChainAt.cons partS690k18h18_2 (ChainAt.cons partS690k18h18_3 (ChainAt.cons partS690k18h18_4 (ChainAt.cons partS690k18h18_5 (ChainAt.cons partS690k18h18_6 (ChainAt.cons partS690k18h18_7 (ChainAt.cons partS690k18h18_8 (ChainAt.cons partS690k18h18_9 (ChainAt.cons partS690k18h18_10 (ChainAt.cons partS690k18h18_11 (ChainAt.cons partS690k18h18_12 (chainS690k18h18_13)))))))))))))

theorem rangeS690k18h18 : Section true 690 714 18 18 :=
  section_of (p:=9678) (u:=100394) (P:=46310) coverS690k18h18 tollS690k18h18 gainS690k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
