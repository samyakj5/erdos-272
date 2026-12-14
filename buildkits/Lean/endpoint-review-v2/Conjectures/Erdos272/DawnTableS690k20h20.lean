module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k20h20 : Mid.Policy := ⟨690, 739, 8, 5, 10455, 101689, false⟩

private theorem gainS690k20h20 : WorstPoint.Gram.checkGain true 20 51579 690 50 = true := by
  decide +kernel

private theorem tollS690k20h20 : WorstPoint.hitToll policyS690k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k20h20_0 : entry true policyS690k20h20 20 20 254000 156514 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_1 : entry true policyS690k20h20 20 20 156514 141260 5 1585677 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_2 : entry true policyS690k20h20 20 20 141260 135065 5 1506585 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_3 : entry true policyS690k20h20 20 20 135065 132380 5 1473249 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_4 : entry true policyS690k20h20 20 20 132380 131396 5 1458565 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_5 : entry true policyS690k20h20 20 20 131396 131036 5 1453145 0 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_7 : entry true policyS690k20h20 20 20 131036 122319 5 1451157 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_8 : entry true policyS690k20h20 20 20 122319 114784 5 1402167 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_9 : entry true policyS690k20h20 20 20 114784 110065 5 1358393 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_10 : entry true policyS690k20h20 20 20 110065 107503 5 1330243 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_11 : entry true policyS690k20h20 20 20 107503 106446 5 1314709 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_12 : entry true policyS690k20h20 20 20 106446 105985 5 1308245 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_13 : entry true policyS690k20h20 20 20 105985 105516 5 1305414 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_14 : entry true policyS690k20h20 20 20 105516 104973 5 1302530 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_15 : entry true policyS690k20h20 20 20 104973 104309 5 1299182 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_16 : entry true policyS690k20h20 20 20 104309 103407 5 1295078 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_17 : entry true policyS690k20h20 20 20 103407 102383 5 1289480 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_18 : entry true policyS690k20h20 20 20 102383 101194 5 1283094 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_19 : entry true policyS690k20h20 20 20 101194 99684 5 1275642 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_20 : entry true policyS690k20h20 20 20 99684 97915 5 1266112 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_21 : entry true policyS690k20h20 20 20 97915 95844 5 1254856 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_22 : entry true policyS690k20h20 20 20 95844 93169 5 1241548 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_23 : entry true policyS690k20h20 20 20 93169 89855 5 1224144 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_24 : entry true policyS690k20h20 20 20 89855 85860 5 1202234 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_25 : entry true policyS690k20h20 20 20 85860 81209 5 1175276 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_26 : entry true policyS690k20h20 20 20 81209 75389 5 1143088 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_27 : entry true policyS690k20h20 20 20 75389 68421 5 1101484 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_28 : entry true policyS690k20h20 20 20 68421 59038 5 1049498 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_29 : entry true policyS690k20h20 20 20 59038 45256 5 975110 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_30 : entry true policyS690k20h20 20 20 45256 23274 4 854140 0 155089 = true := by
  decide +kernel

private theorem partS690k20h20_31 : entry true policyS690k20h20 20 20 23274 0 3 613434 0 155089 = true := by
  decide +kernel

private theorem chainS690k20h20_27 : ChainAt true policyS690k20h20 20 20 75389 0 155089 :=
  ChainAt.cons partS690k20h20_27 (ChainAt.cons partS690k20h20_28 (ChainAt.cons partS690k20h20_29 (ChainAt.cons partS690k20h20_30 (ChainAt.endAt partS690k20h20_31))))

private theorem chainS690k20h20_13 : ChainAt true policyS690k20h20 20 20 105985 0 155089 :=
  ChainAt.cons partS690k20h20_13 (ChainAt.cons partS690k20h20_14 (ChainAt.cons partS690k20h20_15 (ChainAt.cons partS690k20h20_16 (ChainAt.cons partS690k20h20_17 (ChainAt.cons partS690k20h20_18 (ChainAt.cons partS690k20h20_19 (ChainAt.cons partS690k20h20_20 (ChainAt.cons partS690k20h20_21 (ChainAt.cons partS690k20h20_22 (ChainAt.cons partS690k20h20_23 (ChainAt.cons partS690k20h20_24 (ChainAt.cons partS690k20h20_25 (ChainAt.cons partS690k20h20_26 (chainS690k20h20_27))))))))))))))

private theorem partS690k20h20_32 : entry true policyS690k20h20 20 20 131036 122983 5 1451157 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_33 : entry true policyS690k20h20 20 20 122983 118502 5 1405959 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_34 : entry true policyS690k20h20 20 20 118502 115954 5 1380167 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_35 : entry true policyS690k20h20 20 20 115954 114409 5 1365283 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_36 : entry true policyS690k20h20 20 20 114409 113531 5 1356177 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_37 : entry true policyS690k20h20 20 20 113531 113057 5 1350977 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_38 : entry true policyS690k20h20 20 20 113057 112787 5 1348159 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_39 : entry true policyS690k20h20 20 20 112787 112495 5 1346553 155089 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_41 : entry true policyS690k20h20 20 20 112495 109814 5 1344813 155089 206728 = true := by
  decide +kernel

private theorem partS690k20h20_42 : entry true policyS690k20h20 20 20 109814 108365 5 1328729 155089 206728 = true := by
  decide +kernel

private theorem partS690k20h20_43 : entry true policyS690k20h20 20 20 108365 107746 5 1319955 155089 206728 = true := by
  decide +kernel

private theorem partS690k20h20_44 : entry true policyS690k20h20 20 20 107746 107457 5 1316189 155089 206728 = true := by
  decide +kernel

private theorem partS690k20h20_46 : entry true policyS690k20h20 20 20 107457 105785 5 1314427 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_47 : entry true policyS690k20h20 20 20 105785 104769 5 1304186 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_48 : entry true policyS690k20h20 20 20 104769 103473 5 1297922 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_49 : entry true policyS690k20h20 20 20 103473 101944 5 1289890 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_50 : entry true policyS690k20h20 20 20 101944 100115 5 1280348 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_51 : entry true policyS690k20h20 20 20 100115 97810 5 1268840 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_52 : entry true policyS690k20h20 20 20 97810 95030 5 1254184 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_53 : entry true policyS690k20h20 20 20 95030 91446 5 1236278 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_54 : entry true policyS690k20h20 20 20 91446 86794 5 1212802 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_55 : entry true policyS690k20h20 20 20 86794 80962 5 1181634 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_56 : entry true policyS690k20h20 20 20 80962 72475 5 1141354 155089 180908 = true := by
  decide +kernel

private theorem partS690k20h20_57 : entry true policyS690k20h20 20 20 72475 57524 5 1080048 155089 180908 = true := by
  decide +kernel

private theorem chainS690k20h20_58 : ChainAt true policyS690k20h20 20 20 57524 155089 180908 :=
  ChainAt.close (by decide +kernel : min 180908 (Maple.exteriorCost 57524) < 155089)

private theorem chainS690k20h20_52 : ChainAt true policyS690k20h20 20 20 97810 155089 180908 :=
  ChainAt.cons partS690k20h20_52 (ChainAt.cons partS690k20h20_53 (ChainAt.cons partS690k20h20_54 (ChainAt.cons partS690k20h20_55 (ChainAt.cons partS690k20h20_56 (ChainAt.cons partS690k20h20_57 (chainS690k20h20_58))))))

private theorem partS690k20h20_59 : entry true policyS690k20h20 20 20 107457 106314 5 1314427 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_60 : entry true policyS690k20h20 20 20 106314 105712 5 1307435 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_61 : entry true policyS690k20h20 20 20 105712 105192 5 1303736 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_62 : entry true policyS690k20h20 20 20 105192 104578 5 1300534 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_63 : entry true policyS690k20h20 20 20 104578 103726 5 1296742 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_64 : entry true policyS690k20h20 20 20 103726 102708 5 1291462 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_65 : entry true policyS690k20h20 20 20 102708 101499 5 1285124 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_66 : entry true policyS690k20h20 20 20 101499 99890 5 1277558 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_67 : entry true policyS690k20h20 20 20 99890 97899 5 1267416 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_68 : entry true policyS690k20h20 20 20 97899 95470 5 1254754 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_69 : entry true policyS690k20h20 20 20 95470 92129 5 1239130 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_70 : entry true policyS690k20h20 20 20 92129 87381 5 1217312 180908 206728 = true := by
  decide +kernel

private theorem partS690k20h20_71 : entry true policyS690k20h20 20 20 87381 79925 5 1185612 180908 206728 = true := by
  decide +kernel

private theorem chainS690k20h20_72 : ChainAt true policyS690k20h20 20 20 79925 180908 206728 :=
  ChainAt.close (by decide +kernel : min 206728 (Maple.exteriorCost 79925) < 180908)

private theorem chainS690k20h20_65 : ChainAt true policyS690k20h20 20 20 102708 180908 206728 :=
  ChainAt.cons partS690k20h20_65 (ChainAt.cons partS690k20h20_66 (ChainAt.cons partS690k20h20_67 (ChainAt.cons partS690k20h20_68 (ChainAt.cons partS690k20h20_69 (ChainAt.cons partS690k20h20_70 (ChainAt.cons partS690k20h20_71 (chainS690k20h20_72)))))))

private theorem chainS690k20h20_45 : ChainAt true policyS690k20h20 20 20 107457 155089 206728 :=
  ChainAt.split (mid:=180908) (ChainAt.cons partS690k20h20_46 (ChainAt.cons partS690k20h20_47 (ChainAt.cons partS690k20h20_48 (ChainAt.cons partS690k20h20_49 (ChainAt.cons partS690k20h20_50 (ChainAt.cons partS690k20h20_51 (chainS690k20h20_52))))))) (ChainAt.cons partS690k20h20_59 (ChainAt.cons partS690k20h20_60 (ChainAt.cons partS690k20h20_61 (ChainAt.cons partS690k20h20_62 (ChainAt.cons partS690k20h20_63 (ChainAt.cons partS690k20h20_64 (chainS690k20h20_65)))))))

private theorem partS690k20h20_73 : entry true policyS690k20h20 20 20 112495 110480 5 1344813 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_74 : entry true policyS690k20h20 20 20 110480 108851 5 1332743 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_75 : entry true policyS690k20h20 20 20 108851 107815 5 1322905 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_76 : entry true policyS690k20h20 20 20 107815 107106 5 1316609 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_77 : entry true policyS690k20h20 20 20 107106 106627 5 1312285 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_78 : entry true policyS690k20h20 20 20 106627 106232 5 1309353 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_79 : entry true policyS690k20h20 20 20 106232 105951 5 1306933 206728 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_81 : entry true policyS690k20h20 20 20 105951 104753 5 1305207 206728 223826 = true := by
  decide +kernel

private theorem partS690k20h20_82 : entry true policyS690k20h20 20 20 104753 103239 5 1297824 206728 223826 = true := by
  decide +kernel

private theorem partS690k20h20_83 : entry true policyS690k20h20 20 20 103239 101324 5 1288434 206728 223826 = true := by
  decide +kernel

private theorem partS690k20h20_84 : entry true policyS690k20h20 20 20 101324 98725 5 1276458 206728 223826 = true := by
  decide +kernel

private theorem partS690k20h20_85 : entry true policyS690k20h20 20 20 98725 95110 5 1260022 206728 223826 = true := by
  decide +kernel

private theorem partS690k20h20_86 : entry true policyS690k20h20 20 20 95110 89034 5 1236798 206728 223826 = true := by
  decide +kernel

private theorem chainS690k20h20_87 : ChainAt true policyS690k20h20 20 20 89034 206728 223826 :=
  ChainAt.close (by decide +kernel : min 223826 (Maple.exteriorCost 89034) < 206728)

private theorem chainS690k20h20_84 : ChainAt true policyS690k20h20 20 20 101324 206728 223826 :=
  ChainAt.cons partS690k20h20_84 (ChainAt.cons partS690k20h20_85 (ChainAt.cons partS690k20h20_86 (chainS690k20h20_87)))

private theorem partS690k20h20_88 : entry true policyS690k20h20 20 20 105951 104120 5 1305207 223826 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_89 : entry true policyS690k20h20 20 20 104120 101376 5 1293906 223826 1000000 = true := by
  decide +kernel

private theorem partS690k20h20_90 : entry true policyS690k20h20 20 20 101376 96842 5 1276784 223826 1000000 = true := by
  decide +kernel

private theorem chainS690k20h20_91 : ChainAt true policyS690k20h20 20 20 96842 223826 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 96842) < 223826)

private theorem chainS690k20h20_80 : ChainAt true policyS690k20h20 20 20 105951 206728 1000000 :=
  ChainAt.split (mid:=223826) (ChainAt.cons partS690k20h20_81 (ChainAt.cons partS690k20h20_82 (ChainAt.cons partS690k20h20_83 (chainS690k20h20_84)))) (ChainAt.cons partS690k20h20_88 (ChainAt.cons partS690k20h20_89 (ChainAt.cons partS690k20h20_90 (chainS690k20h20_91))))

private theorem chainS690k20h20_40 : ChainAt true policyS690k20h20 20 20 112495 155089 1000000 :=
  ChainAt.split (mid:=206728) (ChainAt.cons partS690k20h20_41 (ChainAt.cons partS690k20h20_42 (ChainAt.cons partS690k20h20_43 (ChainAt.cons partS690k20h20_44 (chainS690k20h20_45))))) (ChainAt.cons partS690k20h20_73 (ChainAt.cons partS690k20h20_74 (ChainAt.cons partS690k20h20_75 (ChainAt.cons partS690k20h20_76 (ChainAt.cons partS690k20h20_77 (ChainAt.cons partS690k20h20_78 (ChainAt.cons partS690k20h20_79 (chainS690k20h20_80))))))))

private theorem chainS690k20h20_38 : ChainAt true policyS690k20h20 20 20 113057 155089 1000000 :=
  ChainAt.cons partS690k20h20_38 (ChainAt.cons partS690k20h20_39 (chainS690k20h20_40))

private theorem chainS690k20h20_6 : ChainAt true policyS690k20h20 20 20 131036 0 1000000 :=
  ChainAt.split (mid:=155089) (ChainAt.cons partS690k20h20_7 (ChainAt.cons partS690k20h20_8 (ChainAt.cons partS690k20h20_9 (ChainAt.cons partS690k20h20_10 (ChainAt.cons partS690k20h20_11 (ChainAt.cons partS690k20h20_12 (chainS690k20h20_13))))))) (ChainAt.cons partS690k20h20_32 (ChainAt.cons partS690k20h20_33 (ChainAt.cons partS690k20h20_34 (ChainAt.cons partS690k20h20_35 (ChainAt.cons partS690k20h20_36 (ChainAt.cons partS690k20h20_37 (chainS690k20h20_38)))))))

private theorem coverS690k20h20 : Covers true policyS690k20h20 20 20 :=
  ChainAt.cons partS690k20h20_0 (ChainAt.cons partS690k20h20_1 (ChainAt.cons partS690k20h20_2 (ChainAt.cons partS690k20h20_3 (ChainAt.cons partS690k20h20_4 (ChainAt.cons partS690k20h20_5 (chainS690k20h20_6))))))

theorem rangeS690k20h20 : Section true 690 739 20 20 :=
  section_of (p:=10455) (u:=101689) (P:=51579) coverS690k20h20 tollS690k20h20 gainS690k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
