module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW715k21h21 : Mid.Policy := ⟨715, 739, 8, 5, 9963, 99193, false⟩

private theorem gainW715k21h21 : WorstPoint.Gram.checkGain false 21 44200 715 25 = true := by
  decide +kernel

private theorem tollW715k21h21 : WorstPoint.hitToll policyW715k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW715k21h21_0 : entry false policyW715k21h21 21 21 254000 155550 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_1 : entry false policyW715k21h21 21 21 155550 141224 5 1580795 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_2 : entry false policyW715k21h21 21 21 141224 135597 5 1506393 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_3 : entry false policyW715k21h21 21 21 135597 133290 5 1476141 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_4 : entry false policyW715k21h21 21 21 133290 132367 5 1463559 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_5 : entry false policyW715k21h21 21 21 132367 132036 5 1458493 0 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_7 : entry false policyW715k21h21 21 21 132036 123644 5 1456673 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_8 : entry false policyW715k21h21 21 21 123644 116928 5 1409723 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_9 : entry false policyW715k21h21 21 21 116928 112712 5 1370991 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_10 : entry false policyW715k21h21 21 21 112712 110475 5 1346107 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_11 : entry false policyW715k21h21 21 21 110475 109215 5 1332713 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_12 : entry false policyW715k21h21 21 21 109215 108014 5 1325108 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_13 : entry false policyW715k21h21 21 21 108014 106627 5 1317820 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_14 : entry false policyW715k21h21 21 21 106627 104983 5 1309352 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_15 : entry false policyW715k21h21 21 21 104983 103039 5 1299244 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_16 : entry false policyW715k21h21 21 21 103039 100715 5 1287188 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_17 : entry false policyW715k21h21 21 21 100715 97872 5 1272626 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_18 : entry false policyW715k21h21 21 21 97872 94631 5 1254582 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_19 : entry false policyW715k21h21 21 21 94631 90660 5 1233688 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_20 : entry false policyW715k21h21 21 21 90660 85774 5 1207592 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_21 : entry false policyW715k21h21 21 21 85774 80186 5 1174688 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_22 : entry false policyW715k21h21 21 21 80186 73252 5 1135886 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_23 : entry false policyW715k21h21 21 21 73252 64884 5 1085806 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_24 : entry false policyW715k21h21 21 21 64884 53287 5 1022094 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_25 : entry false policyW715k21h21 21 21 53287 36059 5 926560 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_26 : entry false policyW715k21h21 21 21 36059 7746 5 762770 0 156541 = true := by
  decide +kernel

private theorem partW715k21h21_27 : entry false policyW715k21h21 21 21 7746 0 2 355246 0 156541 = true := by
  decide +kernel

private theorem chainW715k21h21_13 : ChainAt false policyW715k21h21 21 21 108014 0 156541 :=
  ChainAt.cons partW715k21h21_13 (ChainAt.cons partW715k21h21_14 (ChainAt.cons partW715k21h21_15 (ChainAt.cons partW715k21h21_16 (ChainAt.cons partW715k21h21_17 (ChainAt.cons partW715k21h21_18 (ChainAt.cons partW715k21h21_19 (ChainAt.cons partW715k21h21_20 (ChainAt.cons partW715k21h21_21 (ChainAt.cons partW715k21h21_22 (ChainAt.cons partW715k21h21_23 (ChainAt.cons partW715k21h21_24 (ChainAt.cons partW715k21h21_25 (ChainAt.cons partW715k21h21_26 (ChainAt.endAt partW715k21h21_27))))))))))))))

private theorem partW715k21h21_28 : entry false policyW715k21h21 21 21 132036 124435 5 1456673 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_29 : entry false policyW715k21h21 21 21 124435 120290 5 1414215 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_30 : entry false policyW715k21h21 21 21 120290 118204 5 1390515 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_31 : entry false policyW715k21h21 21 21 118204 116955 5 1378435 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_32 : entry false policyW715k21h21 21 21 116955 116315 5 1371149 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_33 : entry false policyW715k21h21 21 21 116315 115962 5 1367401 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_34 : entry false policyW715k21h21 21 21 115962 115647 5 1365329 156541 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_36 : entry false policyW715k21h21 21 21 115647 112887 5 1363479 156541 211729 = true := by
  decide +kernel

private theorem partW715k21h21_37 : entry false policyW715k21h21 21 21 112887 111604 5 1347149 156541 211729 = true := by
  decide +kernel

private theorem partW715k21h21_38 : entry false policyW715k21h21 21 21 111604 111054 5 1339489 156541 211729 = true := by
  decide +kernel

private theorem partW715k21h21_39 : entry false policyW715k21h21 21 21 111054 110706 5 1336193 156541 211729 = true := by
  decide +kernel

private theorem partW715k21h21_41 : entry false policyW715k21h21 21 21 110706 109021 5 1334103 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_42 : entry false policyW715k21h21 21 21 109021 107420 5 1323934 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_43 : entry false policyW715k21h21 21 21 107420 105533 5 1314200 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_44 : entry false policyW715k21h21 21 21 105533 103302 5 1302634 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_45 : entry false policyW715k21h21 21 21 103302 100618 5 1288826 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_46 : entry false policyW715k21h21 21 21 100618 97368 5 1272014 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_47 : entry false policyW715k21h21 21 21 97368 93409 5 1251354 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_48 : entry false policyW715k21h21 21 21 93409 88517 5 1225716 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_49 : entry false policyW715k21h21 21 21 88517 82291 5 1193274 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_50 : entry false policyW715k21h21 21 21 82291 73728 5 1150658 156541 184135 = true := by
  decide +kernel

private theorem partW715k21h21_51 : entry false policyW715k21h21 21 21 73728 59121 5 1089318 156541 184135 = true := by
  decide +kernel

private theorem chainW715k21h21_52 : ChainAt false policyW715k21h21 21 21 59121 156541 184135 :=
  ChainAt.close (by decide +kernel : min 184135 (Maple.exteriorCost 59121) < 156541)

private theorem chainW715k21h21_48 : ChainAt false policyW715k21h21 21 21 93409 156541 184135 :=
  ChainAt.cons partW715k21h21_48 (ChainAt.cons partW715k21h21_49 (ChainAt.cons partW715k21h21_50 (ChainAt.cons partW715k21h21_51 (chainW715k21h21_52))))

private theorem partW715k21h21_53 : entry false policyW715k21h21 21 21 110706 109597 5 1334103 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_54 : entry false policyW715k21h21 21 21 109597 108571 5 1327418 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_55 : entry false policyW715k21h21 21 21 108571 107386 5 1321206 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_56 : entry false policyW715k21h21 21 21 107386 106003 5 1313994 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_57 : entry false policyW715k21h21 21 21 106003 104342 5 1305526 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_58 : entry false policyW715k21h21 21 21 104342 102274 5 1295282 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_59 : entry false policyW715k21h21 21 21 102274 99849 5 1282414 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_60 : entry false policyW715k21h21 21 21 99849 96759 5 1267156 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_61 : entry false policyW715k21h21 21 21 96759 92831 5 1247446 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_62 : entry false policyW715k21h21 21 21 92831 87185 5 1221928 184135 211729 = true := by
  decide +kernel

private theorem partW715k21h21_63 : entry false policyW715k21h21 21 21 87185 78193 5 1184286 184135 211729 = true := by
  decide +kernel

private theorem chainW715k21h21_64 : ChainAt false policyW715k21h21 21 21 78193 184135 211729 :=
  ChainAt.close (by decide +kernel : min 211729 (Maple.exteriorCost 78193) < 184135)

private theorem chainW715k21h21_60 : ChainAt false policyW715k21h21 21 21 99849 184135 211729 :=
  ChainAt.cons partW715k21h21_60 (ChainAt.cons partW715k21h21_61 (ChainAt.cons partW715k21h21_62 (ChainAt.cons partW715k21h21_63 (chainW715k21h21_64))))

private theorem chainW715k21h21_40 : ChainAt false policyW715k21h21 21 21 110706 156541 211729 :=
  ChainAt.split (mid:=184135) (ChainAt.cons partW715k21h21_41 (ChainAt.cons partW715k21h21_42 (ChainAt.cons partW715k21h21_43 (ChainAt.cons partW715k21h21_44 (ChainAt.cons partW715k21h21_45 (ChainAt.cons partW715k21h21_46 (ChainAt.cons partW715k21h21_47 (chainW715k21h21_48)))))))) (ChainAt.cons partW715k21h21_53 (ChainAt.cons partW715k21h21_54 (ChainAt.cons partW715k21h21_55 (ChainAt.cons partW715k21h21_56 (ChainAt.cons partW715k21h21_57 (ChainAt.cons partW715k21h21_58 (ChainAt.cons partW715k21h21_59 (chainW715k21h21_60))))))))

private theorem partW715k21h21_65 : entry false policyW715k21h21 21 21 115647 113723 5 1363479 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_66 : entry false policyW715k21h21 21 21 113723 112534 5 1352115 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_67 : entry false policyW715k21h21 21 21 112534 111676 5 1345045 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_68 : entry false policyW715k21h21 21 21 111676 111060 5 1339921 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_69 : entry false policyW715k21h21 21 21 111060 110570 5 1336229 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_70 : entry false policyW715k21h21 21 21 110570 110260 5 1333285 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_71 : entry false policyW715k21h21 21 21 110260 109916 5 1331419 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_72 : entry false policyW715k21h21 21 21 109916 109685 5 1329345 211729 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_74 : entry false policyW715k21h21 21 21 109685 108218 5 1327950 211729 231278 = true := by
  decide +kernel

private theorem partW715k21h21_75 : entry false policyW715k21h21 21 21 108218 106450 5 1319062 211729 231278 = true := by
  decide +kernel

private theorem partW715k21h21_76 : entry false policyW715k21h21 21 21 106450 104268 5 1308268 211729 231278 = true := by
  decide +kernel

private theorem partW715k21h21_77 : entry false policyW715k21h21 21 21 104268 101436 5 1294824 211729 231278 = true := by
  decide +kernel

private theorem partW715k21h21_78 : entry false policyW715k21h21 21 21 101436 97465 5 1277162 211729 231278 = true := by
  decide +kernel

private theorem partW715k21h21_79 : entry false policyW715k21h21 21 21 97465 91174 5 1251976 211729 231278 = true := by
  decide +kernel

private theorem chainW715k21h21_80 : ChainAt false policyW715k21h21 21 21 91174 211729 231278 :=
  ChainAt.close (by decide +kernel : min 231278 (Maple.exteriorCost 91174) < 211729)

private theorem chainW715k21h21_77 : ChainAt false policyW715k21h21 21 21 104268 211729 231278 :=
  ChainAt.cons partW715k21h21_77 (ChainAt.cons partW715k21h21_78 (ChainAt.cons partW715k21h21_79 (chainW715k21h21_80)))

private theorem partW715k21h21_81 : entry false policyW715k21h21 21 21 109685 107936 5 1327951 231278 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_82 : entry false policyW715k21h21 21 21 107936 105237 5 1317346 231278 1000000 = true := by
  decide +kernel

private theorem partW715k21h21_83 : entry false policyW715k21h21 21 21 105237 100944 5 1300812 231278 1000000 = true := by
  decide +kernel

private theorem chainW715k21h21_84 : ChainAt false policyW715k21h21 21 21 100944 231278 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 100944) < 231278)

private theorem chainW715k21h21_73 : ChainAt false policyW715k21h21 21 21 109685 211729 1000000 :=
  ChainAt.split (mid:=231278) (ChainAt.cons partW715k21h21_74 (ChainAt.cons partW715k21h21_75 (ChainAt.cons partW715k21h21_76 (chainW715k21h21_77)))) (ChainAt.cons partW715k21h21_81 (ChainAt.cons partW715k21h21_82 (ChainAt.cons partW715k21h21_83 (chainW715k21h21_84))))

private theorem chainW715k21h21_35 : ChainAt false policyW715k21h21 21 21 115647 156541 1000000 :=
  ChainAt.split (mid:=211729) (ChainAt.cons partW715k21h21_36 (ChainAt.cons partW715k21h21_37 (ChainAt.cons partW715k21h21_38 (ChainAt.cons partW715k21h21_39 (chainW715k21h21_40))))) (ChainAt.cons partW715k21h21_65 (ChainAt.cons partW715k21h21_66 (ChainAt.cons partW715k21h21_67 (ChainAt.cons partW715k21h21_68 (ChainAt.cons partW715k21h21_69 (ChainAt.cons partW715k21h21_70 (ChainAt.cons partW715k21h21_71 (ChainAt.cons partW715k21h21_72 (chainW715k21h21_73)))))))))

private theorem chainW715k21h21_34 : ChainAt false policyW715k21h21 21 21 115962 156541 1000000 :=
  ChainAt.cons partW715k21h21_34 (chainW715k21h21_35)

private theorem chainW715k21h21_6 : ChainAt false policyW715k21h21 21 21 132036 0 1000000 :=
  ChainAt.split (mid:=156541) (ChainAt.cons partW715k21h21_7 (ChainAt.cons partW715k21h21_8 (ChainAt.cons partW715k21h21_9 (ChainAt.cons partW715k21h21_10 (ChainAt.cons partW715k21h21_11 (ChainAt.cons partW715k21h21_12 (chainW715k21h21_13))))))) (ChainAt.cons partW715k21h21_28 (ChainAt.cons partW715k21h21_29 (ChainAt.cons partW715k21h21_30 (ChainAt.cons partW715k21h21_31 (ChainAt.cons partW715k21h21_32 (ChainAt.cons partW715k21h21_33 (chainW715k21h21_34)))))))

private theorem coverW715k21h21 : Covers false policyW715k21h21 21 21 :=
  ChainAt.cons partW715k21h21_0 (ChainAt.cons partW715k21h21_1 (ChainAt.cons partW715k21h21_2 (ChainAt.cons partW715k21h21_3 (ChainAt.cons partW715k21h21_4 (ChainAt.cons partW715k21h21_5 (chainW715k21h21_6))))))

theorem rangeW715k21h21 : Section false 715 739 21 21 :=
  section_of (p:=9963) (u:=99193) (P:=44200) coverW715k21h21 tollW715k21h21 gainW715k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
