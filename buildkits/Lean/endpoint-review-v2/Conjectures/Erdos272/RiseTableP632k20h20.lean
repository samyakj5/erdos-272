module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 632 to 660, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP632k20h20 : Mid.Policy := ⟨632, 660, 8, 5, 10814, 99763, false⟩

private theorem gainP632k20h20 : WorstPoint.Gram.checkGain false 20 41535 632 29 = true := by
  decide +kernel

private theorem tollP632k20h20 : WorstPoint.hitToll policyP632k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP632k20h20_0 : entry false policyP632k20h20 20 20 254000 171679 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_1 : entry false policyP632k20h20 20 20 171679 156487 5 1660569 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_2 : entry false policyP632k20h20 20 20 156487 149148 5 1585539 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_3 : entry false policyP632k20h20 20 20 149148 145603 5 1547989 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_4 : entry false policyP632k20h20 20 20 145603 143610 5 1529521 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_5 : entry false policyP632k20h20 20 20 143610 142616 5 1519039 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_6 : entry false policyP632k20h20 20 20 142616 142114 5 1513783 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_7 : entry false policyP632k20h20 20 20 142114 141885 5 1511123 0 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_9 : entry false policyP632k20h20 20 20 141885 132676 5 1509907 0 171192 = true := by
  decide +kernel

private theorem partP632k20h20_10 : entry false policyP632k20h20 20 20 132676 128924 5 1460191 0 171192 = true := by
  decide +kernel

private theorem partP632k20h20_11 : entry false policyP632k20h20 20 20 128924 127602 5 1439441 0 171192 = true := by
  decide +kernel

private theorem partP632k20h20_12 : entry false policyP632k20h20 20 20 127602 126904 5 1432059 0 171192 = true := by
  decide +kernel

private theorem partP632k20h20_13 : entry false policyP632k20h20 20 20 126904 126605 5 1428145 0 171192 = true := by
  decide +kernel

private theorem partP632k20h20_15 : entry false policyP632k20h20 20 20 126605 119771 5 1426465 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_16 : entry false policyP632k20h20 20 20 119771 113802 5 1387519 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_17 : entry false policyP632k20h20 20 20 113802 109663 5 1352585 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_18 : entry false policyP632k20h20 20 20 109663 107493 5 1327819 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_19 : entry false policyP632k20h20 20 20 107493 106214 5 1314647 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_20 : entry false policyP632k20h20 20 20 106214 105483 5 1306821 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_21 : entry false policyP632k20h20 20 20 105483 105147 5 1302327 0 85596 = true := by
  decide +kernel

private theorem partP632k20h20_23 : entry false policyP632k20h20 20 20 105147 102280 5 1300257 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_24 : entry false policyP632k20h20 20 20 102280 98560 5 1282450 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_25 : entry false policyP632k20h20 20 20 98560 93427 5 1258972 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_26 : entry false policyP632k20h20 20 20 93427 86538 5 1225834 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_27 : entry false policyP632k20h20 20 20 86538 77185 5 1179894 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_28 : entry false policyP632k20h20 20 20 77185 64419 5 1114488 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_29 : entry false policyP632k20h20 20 20 64419 46750 5 1018436 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_30 : entry false policyP632k20h20 20 20 46750 21413 4 868070 0 42798 = true := by
  decide +kernel

private theorem partP632k20h20_31 : entry false policyP632k20h20 20 20 21413 0 3 588528 0 42798 = true := by
  decide +kernel

private theorem chainP632k20h20_27 : ChainAt false policyP632k20h20 20 20 86538 0 42798 :=
  ChainAt.cons partP632k20h20_27 (ChainAt.cons partP632k20h20_28 (ChainAt.cons partP632k20h20_29 (ChainAt.cons partP632k20h20_30 (ChainAt.endAt partP632k20h20_31))))

private theorem partP632k20h20_32 : entry false policyP632k20h20 20 20 105147 103377 5 1249529 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_33 : entry false policyP632k20h20 20 20 103377 101284 5 1237264 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_34 : entry false policyP632k20h20 20 20 101284 98464 5 1222590 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_35 : entry false policyP632k20h20 20 20 98464 94629 5 1202514 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_36 : entry false policyP632k20h20 20 20 94629 89468 5 1174618 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_37 : entry false policyP632k20h20 20 20 89468 82552 5 1135902 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_38 : entry false policyP632k20h20 20 20 82552 73214 5 1081658 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_39 : entry false policyP632k20h20 20 20 73214 60622 5 1003328 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_40 : entry false policyP632k20h20 20 20 60622 43171 5 885600 42798 85596 = true := by
  decide +kernel

private theorem partP632k20h20_41 : entry false policyP632k20h20 20 20 43171 17984 5 685186 42798 85596 = true := by
  decide +kernel

private theorem chainP632k20h20_42 : ChainAt false policyP632k20h20 20 20 17984 42798 85596 :=
  ChainAt.close (by decide +kernel : min 85596 (Maple.exteriorCost 17984) < 42798)

private theorem chainP632k20h20_36 : ChainAt false policyP632k20h20 20 20 94629 42798 85596 :=
  ChainAt.cons partP632k20h20_36 (ChainAt.cons partP632k20h20_37 (ChainAt.cons partP632k20h20_38 (ChainAt.cons partP632k20h20_39 (ChainAt.cons partP632k20h20_40 (ChainAt.cons partP632k20h20_41 (chainP632k20h20_42))))))

private theorem chainP632k20h20_22 : ChainAt false policyP632k20h20 20 20 105147 0 85596 :=
  ChainAt.split (mid:=42798) (ChainAt.cons partP632k20h20_23 (ChainAt.cons partP632k20h20_24 (ChainAt.cons partP632k20h20_25 (ChainAt.cons partP632k20h20_26 (chainP632k20h20_27))))) (ChainAt.cons partP632k20h20_32 (ChainAt.cons partP632k20h20_33 (ChainAt.cons partP632k20h20_34 (ChainAt.cons partP632k20h20_35 (chainP632k20h20_36)))))

private theorem partP632k20h20_43 : entry false policyP632k20h20 20 20 126605 118493 5 1344957 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_44 : entry false policyP632k20h20 20 20 118493 114331 5 1288139 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_45 : entry false policyP632k20h20 20 20 114331 111693 5 1257831 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_46 : entry false policyP632k20h20 20 20 111693 110201 5 1238173 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_47 : entry false policyP632k20h20 20 20 110201 109440 5 1226893 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_48 : entry false policyP632k20h20 20 20 109440 109037 5 1221093 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_49 : entry false policyP632k20h20 20 20 109037 108633 5 1218009 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_50 : entry false policyP632k20h20 20 20 108633 108397 5 1214907 85596 171192 = true := by
  decide +kernel

private theorem partP632k20h20_52 : entry false policyP632k20h20 20 20 108397 105926 5 1213091 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_53 : entry false policyP632k20h20 20 20 105926 104485 5 1193881 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_54 : entry false policyP632k20h20 20 20 104485 103598 5 1182510 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_55 : entry false policyP632k20h20 20 20 103598 102459 5 1175446 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_56 : entry false policyP632k20h20 20 20 102459 100955 5 1166302 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_57 : entry false policyP632k20h20 20 20 100955 98944 5 1154096 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_58 : entry false policyP632k20h20 20 20 98944 96178 5 1137536 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_59 : entry false policyP632k20h20 20 20 96178 92469 5 1114280 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_60 : entry false policyP632k20h20 20 20 92469 87544 5 1082160 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_61 : entry false policyP632k20h20 20 20 87544 80899 5 1037668 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_62 : entry false policyP632k20h20 20 20 80899 71870 5 973720 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_63 : entry false policyP632k20h20 20 20 71870 59403 5 877570 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_64 : entry false policyP632k20h20 20 20 59403 41461 5 717520 85596 128394 = true := by
  decide +kernel

private theorem partP632k20h20_65 : entry false policyP632k20h20 20 20 41461 6807 5 263358 85596 128394 = true := by
  decide +kernel

private theorem chainP632k20h20_66 : ChainAt false policyP632k20h20 20 20 6807 85596 128394 :=
  ChainAt.close (by decide +kernel : min 128394 (Maple.exteriorCost 6807) < 85596)

private theorem chainP632k20h20_55 : ChainAt false policyP632k20h20 20 20 103598 85596 128394 :=
  ChainAt.cons partP632k20h20_55 (ChainAt.cons partP632k20h20_56 (ChainAt.cons partP632k20h20_57 (ChainAt.cons partP632k20h20_58 (ChainAt.cons partP632k20h20_59 (ChainAt.cons partP632k20h20_60 (ChainAt.cons partP632k20h20_61 (ChainAt.cons partP632k20h20_62 (ChainAt.cons partP632k20h20_63 (ChainAt.cons partP632k20h20_64 (ChainAt.cons partP632k20h20_65 (chainP632k20h20_66)))))))))))

private theorem partP632k20h20_67 : entry false policyP632k20h20 20 20 108397 106035 5 1139273 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_68 : entry false policyP632k20h20 20 20 106035 104542 5 1117515 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_69 : entry false policyP632k20h20 20 20 104542 103676 5 1103471 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_70 : entry false policyP632k20h20 20 20 103676 102787 5 1095216 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_71 : entry false policyP632k20h20 20 20 102787 101605 5 1086658 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_72 : entry false policyP632k20h20 20 20 101605 100030 5 1075138 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_73 : entry false policyP632k20h20 20 20 100030 97740 5 1059532 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_74 : entry false policyP632k20h20 20 20 97740 94740 5 1036280 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_75 : entry false policyP632k20h20 20 20 94740 90595 5 1004722 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_76 : entry false policyP632k20h20 20 20 90595 84861 5 958780 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_77 : entry false policyP632k20h20 20 20 84861 76911 5 889722 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_78 : entry false policyP632k20h20 20 20 76911 65215 5 778992 128394 171192 = true := by
  decide +kernel

private theorem partP632k20h20_79 : entry false policyP632k20h20 20 20 65215 44150 5 546744 128394 171192 = true := by
  decide +kernel

private theorem chainP632k20h20_80 : ChainAt false policyP632k20h20 20 20 44150 128394 171192 :=
  ChainAt.close (by decide +kernel : min 171192 (Maple.exteriorCost 44150) < 128394)

private theorem chainP632k20h20_70 : ChainAt false policyP632k20h20 20 20 103676 128394 171192 :=
  ChainAt.cons partP632k20h20_70 (ChainAt.cons partP632k20h20_71 (ChainAt.cons partP632k20h20_72 (ChainAt.cons partP632k20h20_73 (ChainAt.cons partP632k20h20_74 (ChainAt.cons partP632k20h20_75 (ChainAt.cons partP632k20h20_76 (ChainAt.cons partP632k20h20_77 (ChainAt.cons partP632k20h20_78 (ChainAt.cons partP632k20h20_79 (chainP632k20h20_80))))))))))

private theorem chainP632k20h20_51 : ChainAt false policyP632k20h20 20 20 108397 85596 171192 :=
  ChainAt.split (mid:=128394) (ChainAt.cons partP632k20h20_52 (ChainAt.cons partP632k20h20_53 (ChainAt.cons partP632k20h20_54 (chainP632k20h20_55)))) (ChainAt.cons partP632k20h20_67 (ChainAt.cons partP632k20h20_68 (ChainAt.cons partP632k20h20_69 (chainP632k20h20_70))))

private theorem chainP632k20h20_14 : ChainAt false policyP632k20h20 20 20 126605 0 171192 :=
  ChainAt.split (mid:=85596) (ChainAt.cons partP632k20h20_15 (ChainAt.cons partP632k20h20_16 (ChainAt.cons partP632k20h20_17 (ChainAt.cons partP632k20h20_18 (ChainAt.cons partP632k20h20_19 (ChainAt.cons partP632k20h20_20 (ChainAt.cons partP632k20h20_21 (chainP632k20h20_22)))))))) (ChainAt.cons partP632k20h20_43 (ChainAt.cons partP632k20h20_44 (ChainAt.cons partP632k20h20_45 (ChainAt.cons partP632k20h20_46 (ChainAt.cons partP632k20h20_47 (ChainAt.cons partP632k20h20_48 (ChainAt.cons partP632k20h20_49 (ChainAt.cons partP632k20h20_50 (chainP632k20h20_51)))))))))

private theorem chainP632k20h20_13 : ChainAt false policyP632k20h20 20 20 126904 0 171192 :=
  ChainAt.cons partP632k20h20_13 (chainP632k20h20_14)

private theorem partP632k20h20_81 : entry false policyP632k20h20 20 20 141885 132248 5 1354471 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_82 : entry false policyP632k20h20 20 20 132248 125240 5 1274919 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_83 : entry false policyP632k20h20 20 20 125240 120042 5 1212495 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_84 : entry false policyP632k20h20 20 20 120042 116233 5 1163121 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_85 : entry false policyP632k20h20 20 20 116233 113078 5 1124957 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_86 : entry false policyP632k20h20 20 20 113078 110605 5 1091869 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_87 : entry false policyP632k20h20 20 20 110605 108639 5 1064871 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_88 : entry false policyP632k20h20 20 20 108639 106899 5 1042661 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_89 : entry false policyP632k20h20 20 20 106899 105442 5 1022399 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_90 : entry false policyP632k20h20 20 20 105442 104152 5 1004951 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_91 : entry false policyP632k20h20 20 20 104152 103067 5 989109 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_92 : entry false policyP632k20h20 20 20 103067 101940 5 975476 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_93 : entry false policyP632k20h20 20 20 101940 100195 5 960996 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_94 : entry false policyP632k20h20 20 20 100195 97347 5 937878 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_95 : entry false policyP632k20h20 20 20 97347 92988 5 898072 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_96 : entry false policyP632k20h20 20 20 92988 85899 5 830868 171192 1000000 = true := by
  decide +kernel

private theorem partP632k20h20_97 : entry false policyP632k20h20 20 20 85899 73296 5 694978 171192 1000000 = true := by
  decide +kernel

private theorem chainP632k20h20_98 : ChainAt false policyP632k20h20 20 20 73296 171192 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73296) < 171192)

private theorem chainP632k20h20_85 : ChainAt false policyP632k20h20 20 20 116233 171192 1000000 :=
  ChainAt.cons partP632k20h20_85 (ChainAt.cons partP632k20h20_86 (ChainAt.cons partP632k20h20_87 (ChainAt.cons partP632k20h20_88 (ChainAt.cons partP632k20h20_89 (ChainAt.cons partP632k20h20_90 (ChainAt.cons partP632k20h20_91 (ChainAt.cons partP632k20h20_92 (ChainAt.cons partP632k20h20_93 (ChainAt.cons partP632k20h20_94 (ChainAt.cons partP632k20h20_95 (ChainAt.cons partP632k20h20_96 (ChainAt.cons partP632k20h20_97 (chainP632k20h20_98)))))))))))))

private theorem chainP632k20h20_8 : ChainAt false policyP632k20h20 20 20 141885 0 1000000 :=
  ChainAt.split (mid:=171192) (ChainAt.cons partP632k20h20_9 (ChainAt.cons partP632k20h20_10 (ChainAt.cons partP632k20h20_11 (ChainAt.cons partP632k20h20_12 (chainP632k20h20_13))))) (ChainAt.cons partP632k20h20_81 (ChainAt.cons partP632k20h20_82 (ChainAt.cons partP632k20h20_83 (ChainAt.cons partP632k20h20_84 (chainP632k20h20_85)))))

private theorem coverP632k20h20 : Covers false policyP632k20h20 20 20 :=
  ChainAt.cons partP632k20h20_0 (ChainAt.cons partP632k20h20_1 (ChainAt.cons partP632k20h20_2 (ChainAt.cons partP632k20h20_3 (ChainAt.cons partP632k20h20_4 (ChainAt.cons partP632k20h20_5 (ChainAt.cons partP632k20h20_6 (ChainAt.cons partP632k20h20_7 (chainP632k20h20_8))))))))

theorem rangeP632k20h20 : Section false 632 660 20 20 :=
  section_of (p:=10814) (u:=99763) (P:=41535) coverP632k20h20 tollP632k20h20 gainP632k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
