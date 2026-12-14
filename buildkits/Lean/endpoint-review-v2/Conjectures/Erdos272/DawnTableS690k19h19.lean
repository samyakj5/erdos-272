module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 714, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k19h19 : Mid.Policy := ⟨690, 714, 8, 5, 9892, 101364, false⟩

private theorem gainS690k19h19 : WorstPoint.Gram.checkGain true 19 49082 690 25 = true := by
  decide +kernel

private theorem tollS690k19h19 : WorstPoint.hitToll policyS690k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k19h19_0 : entry true policyS690k19h19 19 19 254000 146990 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_1 : entry true policyS690k19h19 19 19 146990 129058 5 1536773 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_2 : entry true policyS690k19h19 19 19 129058 121312 5 1440187 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_3 : entry true policyS690k19h19 19 19 121312 111856 5 1396397 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_4 : entry true policyS690k19h19 19 19 111856 104825 5 1340997 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_5 : entry true policyS690k19h19 19 19 104825 100264 5 1298269 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_6 : entry true policyS690k19h19 19 19 100264 97493 5 1269781 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_7 : entry true policyS690k19h19 19 19 97493 95899 5 1252157 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_8 : entry true policyS690k19h19 19 19 95899 94956 5 1241905 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_9 : entry true policyS690k19h19 19 19 94956 94388 5 1235799 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_10 : entry true policyS690k19h19 19 19 94388 94091 5 1232107 0 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_12 : entry true policyS690k19h19 19 19 94091 88705 5 1230173 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_13 : entry true policyS690k19h19 19 19 88705 86024 5 1194537 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_14 : entry true policyS690k19h19 19 19 86024 84662 5 1176395 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_15 : entry true policyS690k19h19 19 19 84662 83676 5 1167070 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_16 : entry true policyS690k19h19 19 19 83676 82463 5 1160274 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_17 : entry true policyS690k19h19 19 19 82463 80897 5 1151856 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_18 : entry true policyS690k19h19 19 19 80897 78947 5 1140896 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_19 : entry true policyS690k19h19 19 19 78947 76410 5 1127102 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_20 : entry true policyS690k19h19 19 19 76410 72781 5 1108896 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_21 : entry true policyS690k19h19 19 19 72781 67975 5 1082320 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_22 : entry true policyS690k19h19 19 19 67975 61398 5 1046082 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_23 : entry true policyS690k19h19 19 19 61398 52541 5 994346 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_24 : entry true policyS690k19h19 19 19 52541 39926 4 920074 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_25 : entry true policyS690k19h19 19 19 39926 18626 4 802460 0 105147 = true := by
  decide +kernel

private theorem partS690k19h19_26 : entry true policyS690k19h19 19 19 18626 0 2 549110 0 105147 = true := by
  decide +kernel

private theorem chainS690k19h19_13 : ChainAt true policyS690k19h19 19 19 88705 0 105147 :=
  ChainAt.cons partS690k19h19_13 (ChainAt.cons partS690k19h19_14 (ChainAt.cons partS690k19h19_15 (ChainAt.cons partS690k19h19_16 (ChainAt.cons partS690k19h19_17 (ChainAt.cons partS690k19h19_18 (ChainAt.cons partS690k19h19_19 (ChainAt.cons partS690k19h19_20 (ChainAt.cons partS690k19h19_21 (ChainAt.cons partS690k19h19_22 (ChainAt.cons partS690k19h19_23 (ChainAt.cons partS690k19h19_24 (ChainAt.cons partS690k19h19_25 (ChainAt.endAt partS690k19h19_26)))))))))))))

private theorem partS690k19h19_27 : entry true policyS690k19h19 19 19 94091 92952 5 1230173 105147 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_28 : entry true policyS690k19h19 19 19 92952 91854 5 1222723 105147 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_29 : entry true policyS690k19h19 19 19 91854 91253 5 1215499 105147 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_30 : entry true policyS690k19h19 19 19 91253 90873 5 1211527 105147 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_32 : entry true policyS690k19h19 19 19 90873 88261 5 1209007 105147 153666 = true := by
  decide +kernel

private theorem partS690k19h19_33 : entry true policyS690k19h19 19 19 88261 86775 5 1191553 105147 153666 = true := by
  decide +kernel

private theorem partS690k19h19_34 : entry true policyS690k19h19 19 19 86775 86095 5 1181505 105147 153666 = true := by
  decide +kernel

private theorem partS690k19h19_35 : entry true policyS690k19h19 19 19 86095 85779 5 1176879 105147 153666 = true := by
  decide +kernel

private theorem partS690k19h19_37 : entry true policyS690k19h19 19 19 85779 84105 5 1174725 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_38 : entry true policyS690k19h19 19 19 84105 83200 5 1163237 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_39 : entry true policyS690k19h19 19 19 83200 82123 5 1156978 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_40 : entry true policyS690k19h19 19 19 82123 80717 5 1149486 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_41 : entry true policyS690k19h19 19 19 80717 78842 5 1139630 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_42 : entry true policyS690k19h19 19 19 78842 76281 5 1126354 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_43 : entry true policyS690k19h19 19 19 76281 72555 5 1107962 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_44 : entry true policyS690k19h19 19 19 72555 67411 5 1080642 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_45 : entry true policyS690k19h19 19 19 67411 60022 5 1041746 105147 129406 = true := by
  decide +kernel

private theorem partS690k19h19_46 : entry true policyS690k19h19 19 19 60022 49208 5 983176 105147 129406 = true := by
  decide +kernel

private theorem chainS690k19h19_47 : ChainAt true policyS690k19h19 19 19 49208 105147 129406 :=
  ChainAt.close (by decide +kernel : min 129406 (Maple.exteriorCost 49208) < 105147)

private theorem chainS690k19h19_42 : ChainAt true policyS690k19h19 19 19 78842 105147 129406 :=
  ChainAt.cons partS690k19h19_42 (ChainAt.cons partS690k19h19_43 (ChainAt.cons partS690k19h19_44 (ChainAt.cons partS690k19h19_45 (ChainAt.cons partS690k19h19_46 (chainS690k19h19_47)))))

private theorem partS690k19h19_48 : entry true policyS690k19h19 19 19 85779 84629 5 1174725 129406 153666 = true := by
  decide +kernel

private theorem partS690k19h19_49 : entry true policyS690k19h19 19 19 84629 83828 5 1166845 129406 153666 = true := by
  decide +kernel

private theorem partS690k19h19_50 : entry true policyS690k19h19 19 19 83828 83412 5 1161325 129406 153666 = true := by
  decide +kernel

private theorem partS690k19h19_52 : entry true policyS690k19h19 19 19 83412 82123 5 1158446 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_53 : entry true policyS690k19h19 19 19 82123 80373 5 1149486 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_54 : entry true policyS690k19h19 19 19 80373 77982 5 1137206 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_55 : entry true policyS690k19h19 19 19 77982 74595 5 1120212 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_56 : entry true policyS690k19h19 19 19 74595 69604 5 1095684 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_57 : entry true policyS690k19h19 19 19 69604 62287 5 1058504 129406 141536 = true := by
  decide +kernel

private theorem partS690k19h19_58 : entry true policyS690k19h19 19 19 62287 49294 5 1001496 129406 141536 = true := by
  decide +kernel

private theorem chainS690k19h19_59 : ChainAt true policyS690k19h19 19 19 49294 129406 141536 :=
  ChainAt.close (by decide +kernel : min 141536 (Maple.exteriorCost 49294) < 129406)

private theorem chainS690k19h19_53 : ChainAt true policyS690k19h19 19 19 82123 129406 141536 :=
  ChainAt.cons partS690k19h19_53 (ChainAt.cons partS690k19h19_54 (ChainAt.cons partS690k19h19_55 (ChainAt.cons partS690k19h19_56 (ChainAt.cons partS690k19h19_57 (ChainAt.cons partS690k19h19_58 (chainS690k19h19_59))))))

private theorem partS690k19h19_60 : entry true policyS690k19h19 19 19 83412 82221 5 1158447 141536 153666 = true := by
  decide +kernel

private theorem partS690k19h19_61 : entry true policyS690k19h19 19 19 82221 80799 5 1150170 141536 153666 = true := by
  decide +kernel

private theorem partS690k19h19_62 : entry true policyS690k19h19 19 19 80799 78866 5 1140208 141536 153666 = true := by
  decide +kernel

private theorem partS690k19h19_63 : entry true policyS690k19h19 19 19 78866 76125 5 1126524 141536 153666 = true := by
  decide +kernel

private theorem partS690k19h19_64 : entry true policyS690k19h19 19 19 76125 71794 5 1106832 141536 153666 = true := by
  decide +kernel

private theorem partS690k19h19_65 : entry true policyS690k19h19 19 19 71794 65321 5 1074978 141536 153666 = true := by
  decide +kernel

private theorem chainS690k19h19_66 : ChainAt true policyS690k19h19 19 19 65321 141536 153666 :=
  ChainAt.close (by decide +kernel : min 153666 (Maple.exteriorCost 65321) < 141536)

private theorem chainS690k19h19_61 : ChainAt true policyS690k19h19 19 19 82221 141536 153666 :=
  ChainAt.cons partS690k19h19_61 (ChainAt.cons partS690k19h19_62 (ChainAt.cons partS690k19h19_63 (ChainAt.cons partS690k19h19_64 (ChainAt.cons partS690k19h19_65 (chainS690k19h19_66)))))

private theorem chainS690k19h19_51 : ChainAt true policyS690k19h19 19 19 83412 129406 153666 :=
  ChainAt.split (mid:=141536) (ChainAt.cons partS690k19h19_52 (chainS690k19h19_53)) (ChainAt.cons partS690k19h19_60 (chainS690k19h19_61))

private theorem chainS690k19h19_36 : ChainAt true policyS690k19h19 19 19 85779 105147 153666 :=
  ChainAt.split (mid:=129406) (ChainAt.cons partS690k19h19_37 (ChainAt.cons partS690k19h19_38 (ChainAt.cons partS690k19h19_39 (ChainAt.cons partS690k19h19_40 (ChainAt.cons partS690k19h19_41 (chainS690k19h19_42)))))) (ChainAt.cons partS690k19h19_48 (ChainAt.cons partS690k19h19_49 (ChainAt.cons partS690k19h19_50 (chainS690k19h19_51))))

private theorem partS690k19h19_67 : entry true policyS690k19h19 19 19 90873 88975 5 1209007 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_68 : entry true policyS690k19h19 19 19 88975 87601 5 1196349 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_69 : entry true policyS690k19h19 19 19 87601 86449 5 1187101 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_70 : entry true policyS690k19h19 19 19 86449 85646 5 1179291 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_71 : entry true policyS690k19h19 19 19 85646 85112 5 1173815 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_72 : entry true policyS690k19h19 19 19 85112 84466 5 1170161 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_73 : entry true policyS690k19h19 19 19 84466 83989 5 1165723 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_74 : entry true policyS690k19h19 19 19 83989 83663 5 1162437 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_75 : entry true policyS690k19h19 19 19 83663 83374 5 1160185 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_76 : entry true policyS690k19h19 19 19 83374 83131 5 1158185 153666 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_78 : entry true policyS690k19h19 19 19 83131 81993 5 1156499 153666 168337 = true := by
  decide +kernel

private theorem partS690k19h19_79 : entry true policyS690k19h19 19 19 81993 80716 5 1148578 153666 168337 = true := by
  decide +kernel

private theorem partS690k19h19_80 : entry true policyS690k19h19 19 19 80716 78962 5 1139624 153666 168337 = true := by
  decide +kernel

private theorem partS690k19h19_81 : entry true policyS690k19h19 19 19 78962 76258 5 1127208 153666 168337 = true := by
  decide +kernel

private theorem partS690k19h19_82 : entry true policyS690k19h19 19 19 76258 71603 5 1107796 153666 168337 = true := by
  decide +kernel

private theorem partS690k19h19_83 : entry true policyS690k19h19 19 19 71603 62698 5 1073550 153666 168337 = true := by
  decide +kernel

private theorem chainS690k19h19_84 : ChainAt true policyS690k19h19 19 19 62698 153666 168337 :=
  ChainAt.close (by decide +kernel : min 168337 (Maple.exteriorCost 62698) < 153666)

private theorem partS690k19h19_85 : entry true policyS690k19h19 19 19 83131 81082 5 1156499 168337 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_86 : entry true policyS690k19h19 19 19 81082 78297 5 1142198 168337 1000000 = true := by
  decide +kernel

private theorem partS690k19h19_87 : entry true policyS690k19h19 19 19 78297 73131 5 1122466 168337 1000000 = true := by
  decide +kernel

private theorem chainS690k19h19_88 : ChainAt true policyS690k19h19 19 19 73131 168337 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 73131) < 168337)

private theorem chainS690k19h19_77 : ChainAt true policyS690k19h19 19 19 83131 153666 1000000 :=
  ChainAt.split (mid:=168337) (ChainAt.cons partS690k19h19_78 (ChainAt.cons partS690k19h19_79 (ChainAt.cons partS690k19h19_80 (ChainAt.cons partS690k19h19_81 (ChainAt.cons partS690k19h19_82 (ChainAt.cons partS690k19h19_83 (chainS690k19h19_84))))))) (ChainAt.cons partS690k19h19_85 (ChainAt.cons partS690k19h19_86 (ChainAt.cons partS690k19h19_87 (chainS690k19h19_88))))

private theorem chainS690k19h19_31 : ChainAt true policyS690k19h19 19 19 90873 105147 1000000 :=
  ChainAt.split (mid:=153666) (ChainAt.cons partS690k19h19_32 (ChainAt.cons partS690k19h19_33 (ChainAt.cons partS690k19h19_34 (ChainAt.cons partS690k19h19_35 (chainS690k19h19_36))))) (ChainAt.cons partS690k19h19_67 (ChainAt.cons partS690k19h19_68 (ChainAt.cons partS690k19h19_69 (ChainAt.cons partS690k19h19_70 (ChainAt.cons partS690k19h19_71 (ChainAt.cons partS690k19h19_72 (ChainAt.cons partS690k19h19_73 (ChainAt.cons partS690k19h19_74 (ChainAt.cons partS690k19h19_75 (ChainAt.cons partS690k19h19_76 (chainS690k19h19_77)))))))))))

private theorem chainS690k19h19_28 : ChainAt true policyS690k19h19 19 19 92952 105147 1000000 :=
  ChainAt.cons partS690k19h19_28 (ChainAt.cons partS690k19h19_29 (ChainAt.cons partS690k19h19_30 (chainS690k19h19_31)))

private theorem chainS690k19h19_11 : ChainAt true policyS690k19h19 19 19 94091 0 1000000 :=
  ChainAt.split (mid:=105147) (ChainAt.cons partS690k19h19_12 (chainS690k19h19_13)) (ChainAt.cons partS690k19h19_27 (chainS690k19h19_28))

private theorem coverS690k19h19 : Covers true policyS690k19h19 19 19 :=
  ChainAt.cons partS690k19h19_0 (ChainAt.cons partS690k19h19_1 (ChainAt.cons partS690k19h19_2 (ChainAt.cons partS690k19h19_3 (ChainAt.cons partS690k19h19_4 (ChainAt.cons partS690k19h19_5 (ChainAt.cons partS690k19h19_6 (ChainAt.cons partS690k19h19_7 (ChainAt.cons partS690k19h19_8 (ChainAt.cons partS690k19h19_9 (ChainAt.cons partS690k19h19_10 (chainS690k19h19_11)))))))))))

theorem rangeS690k19h19 : Section true 690 714 19 19 :=
  section_of (p:=9892) (u:=101364) (P:=49082) coverS690k19h19 tollS690k19h19 gainS690k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
