module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 702, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k21h21 : Mid.Policy := ⟨690, 702, 8, 5, 10249, 99869, false⟩

private theorem gainW690k21h21 : WorstPoint.Gram.checkGain false 21 44146 690 13 = true := by
  decide +kernel

private theorem tollW690k21h21 : WorstPoint.hitToll policyW690k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k21h21_0 : entry false policyW690k21h21 21 21 254000 158291 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_1 : entry false policyW690k21h21 21 21 158291 145926 5 1594635 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_2 : entry false policyW690k21h21 21 21 145926 141067 5 1531213 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_3 : entry false policyW690k21h21 21 21 141067 139114 5 1505557 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_4 : entry false policyW690k21h21 21 21 139114 138326 5 1495121 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_5 : entry false policyW690k21h21 21 21 138326 138057 5 1490891 0 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_7 : entry false policyW690k21h21 21 21 138057 129613 5 1489443 0 165421 = true := by
  decide +kernel

private theorem partW690k21h21_8 : entry false policyW690k21h21 21 21 129613 127203 5 1443275 0 165421 = true := by
  decide +kernel

private theorem partW690k21h21_9 : entry false policyW690k21h21 21 21 127203 126644 5 1429823 0 165421 = true := by
  decide +kernel

private theorem partW690k21h21_11 : entry false policyW690k21h21 21 21 126644 119951 5 1426685 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_12 : entry false policyW690k21h21 21 21 119951 114841 5 1388559 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_13 : entry false policyW690k21h21 21 21 114841 107836 5 1358728 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_14 : entry false policyW690k21h21 21 21 107836 98876 5 1316736 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_15 : entry false policyW690k21h21 21 21 98876 87871 5 1260984 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_16 : entry false policyW690k21h21 21 21 87871 74538 5 1188922 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_17 : entry false policyW690k21h21 21 21 74538 57731 5 1095266 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_18 : entry false policyW690k21h21 21 21 57731 36228 5 964292 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_19 : entry false policyW690k21h21 21 21 36228 5519 4 764548 0 82710 = true := by
  decide +kernel

private theorem partW690k21h21_20 : entry false policyW690k21h21 21 21 5519 0 2 300360 0 82710 = true := by
  decide +kernel

private theorem chainW690k21h21_13 : ChainAt false policyW690k21h21 21 21 114841 0 82710 :=
  ChainAt.cons partW690k21h21_13 (ChainAt.cons partW690k21h21_14 (ChainAt.cons partW690k21h21_15 (ChainAt.cons partW690k21h21_16 (ChainAt.cons partW690k21h21_17 (ChainAt.cons partW690k21h21_18 (ChainAt.cons partW690k21h21_19 (ChainAt.endAt partW690k21h21_20)))))))

private theorem partW690k21h21_21 : entry false policyW690k21h21 21 21 126644 119935 5 1426685 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_22 : entry false policyW690k21h21 21 21 119935 116980 5 1388466 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_23 : entry false policyW690k21h21 21 21 116980 113280 5 1371294 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_24 : entry false policyW690k21h21 21 21 113280 108639 5 1349484 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_25 : entry false policyW690k21h21 21 21 108639 102996 5 1321618 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_26 : entry false policyW690k21h21 21 21 102996 96504 5 1286920 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_27 : entry false policyW690k21h21 21 21 96504 88615 5 1245804 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_28 : entry false policyW690k21h21 21 21 88615 79621 5 1193932 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_29 : entry false policyW690k21h21 21 21 79621 68741 5 1131888 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_30 : entry false policyW690k21h21 21 21 68741 54088 5 1051942 82710 165421 = true := by
  decide +kernel

private theorem partW690k21h21_31 : entry false policyW690k21h21 21 21 54088 31936 5 933474 82710 165421 = true := by
  decide +kernel

private theorem chainW690k21h21_32 : ChainAt false policyW690k21h21 21 21 31936 82710 165421 :=
  ChainAt.close (by decide +kernel : min 165421 (Maple.exteriorCost 31936) < 82710)

private theorem chainW690k21h21_23 : ChainAt false policyW690k21h21 21 21 116980 82710 165421 :=
  ChainAt.cons partW690k21h21_23 (ChainAt.cons partW690k21h21_24 (ChainAt.cons partW690k21h21_25 (ChainAt.cons partW690k21h21_26 (ChainAt.cons partW690k21h21_27 (ChainAt.cons partW690k21h21_28 (ChainAt.cons partW690k21h21_29 (ChainAt.cons partW690k21h21_30 (ChainAt.cons partW690k21h21_31 (chainW690k21h21_32)))))))))

private theorem chainW690k21h21_10 : ChainAt false policyW690k21h21 21 21 126644 0 165421 :=
  ChainAt.split (mid:=82710) (ChainAt.cons partW690k21h21_11 (ChainAt.cons partW690k21h21_12 (chainW690k21h21_13))) (ChainAt.cons partW690k21h21_21 (ChainAt.cons partW690k21h21_22 (chainW690k21h21_23)))

private theorem partW690k21h21_33 : entry false policyW690k21h21 21 21 138057 131063 5 1489443 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_34 : entry false policyW690k21h21 21 21 131063 127347 5 1451307 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_35 : entry false policyW690k21h21 21 21 127347 125455 5 1430631 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_36 : entry false policyW690k21h21 21 21 125455 124515 5 1419987 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_37 : entry false policyW690k21h21 21 21 124515 124078 5 1414669 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_38 : entry false policyW690k21h21 21 21 124078 123706 5 1412191 165421 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_40 : entry false policyW690k21h21 21 21 123706 120705 5 1410077 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_41 : entry false policyW690k21h21 21 21 120705 118745 5 1392906 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_42 : entry false policyW690k21h21 21 21 118745 116576 5 1381576 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_43 : entry false policyW690k21h21 21 21 116576 113959 5 1368930 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_44 : entry false policyW690k21h21 21 21 113959 110764 5 1353514 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_45 : entry false policyW690k21h21 21 21 110764 107074 5 1334450 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_46 : entry false policyW690k21h21 21 21 107074 102809 5 1312088 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_47 : entry false policyW690k21h21 21 21 102809 97889 5 1285754 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_48 : entry false policyW690k21h21 21 21 97889 91601 5 1254690 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_49 : entry false policyW690k21h21 21 21 91601 82978 5 1213828 165421 227332 = true := by
  decide +kernel

private theorem partW690k21h21_50 : entry false policyW690k21h21 21 21 82978 70054 5 1155438 165421 227332 = true := by
  decide +kernel

private theorem chainW690k21h21_51 : ChainAt false policyW690k21h21 21 21 70054 165421 227332 :=
  ChainAt.close (by decide +kernel : min 227332 (Maple.exteriorCost 70054) < 165421)

private theorem partW690k21h21_52 : entry false policyW690k21h21 21 21 123706 121938 5 1410077 227332 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_53 : entry false policyW690k21h21 21 21 121938 120882 5 1399987 227332 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_54 : entry false policyW690k21h21 21 21 120882 120159 5 1393925 227332 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_55 : entry false policyW690k21h21 21 21 120159 119711 5 1389761 227332 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_56 : entry false policyW690k21h21 21 21 119711 119425 5 1387173 227332 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_58 : entry false policyW690k21h21 21 21 119425 117978 5 1385519 227332 252315 = true := by
  decide +kernel

private theorem partW690k21h21_59 : entry false policyW690k21h21 21 21 117978 117072 5 1377119 227332 252315 = true := by
  decide +kernel

private theorem partW690k21h21_60 : entry false policyW690k21h21 21 21 117072 116610 5 1371833 227332 252315 = true := by
  decide +kernel

private theorem partW690k21h21_61 : entry false policyW690k21h21 21 21 116610 116386 5 1369131 227332 252315 = true := by
  decide +kernel

private theorem partW690k21h21_62 : entry false policyW690k21h21 21 21 116386 116162 5 1367817 227332 252315 = true := by
  decide +kernel

private theorem partW690k21h21_64 : entry false policyW690k21h21 21 21 116162 111144 5 1366502 227332 239823 = true := by
  decide +kernel

private theorem partW690k21h21_65 : entry false policyW690k21h21 21 21 111144 105008 5 1336732 227332 239823 = true := by
  decide +kernel

private theorem partW690k21h21_66 : entry false policyW690k21h21 21 21 105008 96851 5 1299398 227332 239823 = true := by
  decide +kernel

private theorem chainW690k21h21_67 : ChainAt false policyW690k21h21 21 21 96851 227332 239823 :=
  ChainAt.close (by decide +kernel : min 239823 (Maple.exteriorCost 96851) < 227332)

private theorem chainW690k21h21_65 : ChainAt false policyW690k21h21 21 21 111144 227332 239823 :=
  ChainAt.cons partW690k21h21_65 (ChainAt.cons partW690k21h21_66 (chainW690k21h21_67))

private theorem partW690k21h21_68 : entry false policyW690k21h21 21 21 116162 114985 5 1366503 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_69 : entry false policyW690k21h21 21 21 114985 114199 5 1359579 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_70 : entry false policyW690k21h21 21 21 114199 113189 5 1354934 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_71 : entry false policyW690k21h21 21 21 113189 111801 5 1348944 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_72 : entry false policyW690k21h21 21 21 111801 109837 5 1340668 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_73 : entry false policyW690k21h21 21 21 109837 106858 5 1328868 239823 252315 = true := by
  decide +kernel

private theorem partW690k21h21_74 : entry false policyW690k21h21 21 21 106858 98025 5 1310766 239823 252315 = true := by
  decide +kernel

private theorem chainW690k21h21_75 : ChainAt false policyW690k21h21 21 21 98025 239823 252315 :=
  ChainAt.close (by decide +kernel : min 252315 (Maple.exteriorCost 98025) < 239823)

private theorem chainW690k21h21_69 : ChainAt false policyW690k21h21 21 21 114985 239823 252315 :=
  ChainAt.cons partW690k21h21_69 (ChainAt.cons partW690k21h21_70 (ChainAt.cons partW690k21h21_71 (ChainAt.cons partW690k21h21_72 (ChainAt.cons partW690k21h21_73 (ChainAt.cons partW690k21h21_74 (chainW690k21h21_75))))))

private theorem chainW690k21h21_63 : ChainAt false policyW690k21h21 21 21 116162 227332 252315 :=
  ChainAt.split (mid:=239823) (ChainAt.cons partW690k21h21_64 (chainW690k21h21_65)) (ChainAt.cons partW690k21h21_68 (chainW690k21h21_69))

private theorem partW690k21h21_76 : entry false policyW690k21h21 21 21 119425 117589 5 1385519 252315 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_77 : entry false policyW690k21h21 21 21 117589 116019 5 1374853 252315 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_78 : entry false policyW690k21h21 21 21 116019 114672 5 1365665 252315 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_79 : entry false policyW690k21h21 21 21 114672 113306 5 1357732 252315 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_80 : entry false policyW690k21h21 21 21 113306 110985 5 1349640 252315 1000000 = true := by
  decide +kernel

private theorem partW690k21h21_81 : entry false policyW690k21h21 21 21 110985 106848 5 1335778 252315 1000000 = true := by
  decide +kernel

private theorem chainW690k21h21_82 : ChainAt false policyW690k21h21 21 21 106848 252315 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 106848) < 252315)

private theorem chainW690k21h21_57 : ChainAt false policyW690k21h21 21 21 119425 227332 1000000 :=
  ChainAt.split (mid:=252315) (ChainAt.cons partW690k21h21_58 (ChainAt.cons partW690k21h21_59 (ChainAt.cons partW690k21h21_60 (ChainAt.cons partW690k21h21_61 (ChainAt.cons partW690k21h21_62 (chainW690k21h21_63)))))) (ChainAt.cons partW690k21h21_76 (ChainAt.cons partW690k21h21_77 (ChainAt.cons partW690k21h21_78 (ChainAt.cons partW690k21h21_79 (ChainAt.cons partW690k21h21_80 (ChainAt.cons partW690k21h21_81 (chainW690k21h21_82)))))))

private theorem chainW690k21h21_39 : ChainAt false policyW690k21h21 21 21 123706 165421 1000000 :=
  ChainAt.split (mid:=227332) (ChainAt.cons partW690k21h21_40 (ChainAt.cons partW690k21h21_41 (ChainAt.cons partW690k21h21_42 (ChainAt.cons partW690k21h21_43 (ChainAt.cons partW690k21h21_44 (ChainAt.cons partW690k21h21_45 (ChainAt.cons partW690k21h21_46 (ChainAt.cons partW690k21h21_47 (ChainAt.cons partW690k21h21_48 (ChainAt.cons partW690k21h21_49 (ChainAt.cons partW690k21h21_50 (chainW690k21h21_51)))))))))))) (ChainAt.cons partW690k21h21_52 (ChainAt.cons partW690k21h21_53 (ChainAt.cons partW690k21h21_54 (ChainAt.cons partW690k21h21_55 (ChainAt.cons partW690k21h21_56 (chainW690k21h21_57))))))

private theorem chainW690k21h21_6 : ChainAt false policyW690k21h21 21 21 138057 0 1000000 :=
  ChainAt.split (mid:=165421) (ChainAt.cons partW690k21h21_7 (ChainAt.cons partW690k21h21_8 (ChainAt.cons partW690k21h21_9 (chainW690k21h21_10)))) (ChainAt.cons partW690k21h21_33 (ChainAt.cons partW690k21h21_34 (ChainAt.cons partW690k21h21_35 (ChainAt.cons partW690k21h21_36 (ChainAt.cons partW690k21h21_37 (ChainAt.cons partW690k21h21_38 (chainW690k21h21_39)))))))

private theorem coverW690k21h21 : Covers false policyW690k21h21 21 21 :=
  ChainAt.cons partW690k21h21_0 (ChainAt.cons partW690k21h21_1 (ChainAt.cons partW690k21h21_2 (ChainAt.cons partW690k21h21_3 (ChainAt.cons partW690k21h21_4 (ChainAt.cons partW690k21h21_5 (chainW690k21h21_6))))))

theorem rangeW690k21h21 : Section false 690 702 21 21 :=
  section_of (p:=10249) (u:=99869) (P:=44146) coverW690k21h21 tollW690k21h21 gainW690k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
