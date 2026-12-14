module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k21h21 : Mid.Policy := ⟨632, 660, 8, 5, 11269, 100352, false⟩

private theorem gainW632k21h21 : WorstPoint.Gram.checkGain false 21 43090 632 29 = true := by
  decide +kernel

private theorem tollW632k21h21 : WorstPoint.hitToll policyW632k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k21h21_0 : entry false policyW632k21h21 21 21 254000 177340 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_1 : entry false policyW632k21h21 21 21 177340 171870 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_2 : entry false policyW632k21h21 21 21 171870 168313 5 1661491 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_3 : entry false policyW632k21h21 21 21 168313 166610 5 1644241 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_4 : entry false policyW632k21h21 21 21 166610 165846 5 1635917 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_5 : entry false policyW632k21h21 21 21 165846 165525 5 1632169 0 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_7 : entry false policyW632k21h21 21 21 165525 155386 5 1630593 0 209354 = true := by
  decide +kernel

private theorem partW632k21h21_8 : entry false policyW632k21h21 21 21 155386 152136 5 1579963 0 209354 = true := by
  decide +kernel

private theorem partW632k21h21_9 : entry false policyW632k21h21 21 21 152136 151211 5 1563387 0 209354 = true := by
  decide +kernel

private theorem partW632k21h21_10 : entry false policyW632k21h21 21 21 151211 150935 5 1558637 0 209354 = true := by
  decide +kernel

private theorem partW632k21h21_12 : entry false policyW632k21h21 21 21 150935 144085 5 1557217 0 104677 = true := by
  decide +kernel

private theorem partW632k21h21_13 : entry false policyW632k21h21 21 21 144085 141568 5 1521543 0 104677 = true := by
  decide +kernel

private theorem partW632k21h21_14 : entry false policyW632k21h21 21 21 141568 140709 5 1508223 0 104677 = true := by
  decide +kernel

private theorem partW632k21h21_15 : entry false policyW632k21h21 21 21 140709 140331 5 1503649 0 104677 = true := by
  decide +kernel

private theorem partW632k21h21_17 : entry false policyW632k21h21 21 21 140331 134981 5 1501633 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_18 : entry false policyW632k21h21 21 21 134981 129359 5 1472792 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_19 : entry false policyW632k21h21 21 21 129359 122669 5 1441862 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_20 : entry false policyW632k21h21 21 21 122669 113342 5 1404166 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_21 : entry false policyW632k21h21 21 21 113342 100544 5 1349854 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_22 : entry false policyW632k21h21 21 21 100544 84069 5 1271548 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_23 : entry false policyW632k21h21 21 21 84069 63246 5 1162988 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_24 : entry false policyW632k21h21 21 21 63246 36278 5 1009152 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_25 : entry false policyW632k21h21 21 21 36278 0 5 765072 0 52338 = true := by
  decide +kernel

private theorem partW632k21h21_26 : entry false policyW632k21h21 21 21 140331 136618 5 1463440 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_27 : entry false policyW632k21h21 21 21 136618 131368 5 1441346 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_28 : entry false policyW632k21h21 21 21 131368 124358 5 1409468 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_29 : entry false policyW632k21h21 21 21 124358 115619 5 1365646 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_30 : entry false policyW632k21h21 21 21 115619 104499 5 1308776 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_31 : entry false policyW632k21h21 21 21 104499 90361 5 1232260 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_32 : entry false policyW632k21h21 21 21 90361 72682 5 1126714 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_33 : entry false policyW632k21h21 21 21 72682 50373 5 976880 52338 104677 = true := by
  decide +kernel

private theorem partW632k21h21_34 : entry false policyW632k21h21 21 21 50373 21046 5 738924 52338 104677 = true := by
  decide +kernel

private theorem chainW632k21h21_35 : ChainAt false policyW632k21h21 21 21 21046 52338 104677 :=
  ChainAt.close (by decide +kernel : min 104677 (Maple.exteriorCost 21046) < 52338)

private theorem chainW632k21h21_16 : ChainAt false policyW632k21h21 21 21 140331 0 104677 :=
  ChainAt.split (mid:=52338) (ChainAt.cons partW632k21h21_17 (ChainAt.cons partW632k21h21_18 (ChainAt.cons partW632k21h21_19 (ChainAt.cons partW632k21h21_20 (ChainAt.cons partW632k21h21_21 (ChainAt.cons partW632k21h21_22 (ChainAt.cons partW632k21h21_23 (ChainAt.cons partW632k21h21_24 (ChainAt.endAt partW632k21h21_25))))))))) (ChainAt.cons partW632k21h21_26 (ChainAt.cons partW632k21h21_27 (ChainAt.cons partW632k21h21_28 (ChainAt.cons partW632k21h21_29 (ChainAt.cons partW632k21h21_30 (ChainAt.cons partW632k21h21_31 (ChainAt.cons partW632k21h21_32 (ChainAt.cons partW632k21h21_33 (ChainAt.cons partW632k21h21_34 (chainW632k21h21_35))))))))))

private theorem chainW632k21h21_13 : ChainAt false policyW632k21h21 21 21 144085 0 104677 :=
  ChainAt.cons partW632k21h21_13 (ChainAt.cons partW632k21h21_14 (ChainAt.cons partW632k21h21_15 (chainW632k21h21_16)))

private theorem partW632k21h21_36 : entry false policyW632k21h21 21 21 150935 148012 5 1485887 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_37 : entry false policyW632k21h21 21 21 148012 144698 5 1467389 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_38 : entry false policyW632k21h21 21 21 144698 142357 5 1446079 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_39 : entry false policyW632k21h21 21 21 142357 140907 5 1430802 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_40 : entry false policyW632k21h21 21 21 140907 139142 5 1421242 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_41 : entry false policyW632k21h21 21 21 139142 136801 5 1409504 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_42 : entry false policyW632k21h21 21 21 136801 133661 5 1393754 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_43 : entry false policyW632k21h21 21 21 133661 129849 5 1372292 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_44 : entry false policyW632k21h21 21 21 129849 125270 5 1345690 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_45 : entry false policyW632k21h21 21 21 125270 119784 5 1312888 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_46 : entry false policyW632k21h21 21 21 119784 112852 5 1272252 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_47 : entry false policyW632k21h21 21 21 112852 104047 5 1218560 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_48 : entry false policyW632k21h21 21 21 104047 93059 5 1145918 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_49 : entry false policyW632k21h21 21 21 93059 79599 5 1046436 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_50 : entry false policyW632k21h21 21 21 79599 60718 5 905374 104677 209354 = true := by
  decide +kernel

private theorem partW632k21h21_51 : entry false policyW632k21h21 21 21 60718 31614 5 634338 104677 209354 = true := by
  decide +kernel

private theorem chainW632k21h21_52 : ChainAt false policyW632k21h21 21 21 31614 104677 209354 :=
  ChainAt.close (by decide +kernel : min 209354 (Maple.exteriorCost 31614) < 104677)

private theorem chainW632k21h21_51 : ChainAt false policyW632k21h21 21 21 60718 104677 209354 :=
  ChainAt.cons partW632k21h21_51 (chainW632k21h21_52)

private theorem chainW632k21h21_37 : ChainAt false policyW632k21h21 21 21 148012 104677 209354 :=
  ChainAt.cons partW632k21h21_37 (ChainAt.cons partW632k21h21_38 (ChainAt.cons partW632k21h21_39 (ChainAt.cons partW632k21h21_40 (ChainAt.cons partW632k21h21_41 (ChainAt.cons partW632k21h21_42 (ChainAt.cons partW632k21h21_43 (ChainAt.cons partW632k21h21_44 (ChainAt.cons partW632k21h21_45 (ChainAt.cons partW632k21h21_46 (ChainAt.cons partW632k21h21_47 (ChainAt.cons partW632k21h21_48 (ChainAt.cons partW632k21h21_49 (ChainAt.cons partW632k21h21_50 (chainW632k21h21_51))))))))))))))

private theorem chainW632k21h21_11 : ChainAt false policyW632k21h21 21 21 150935 0 209354 :=
  ChainAt.split (mid:=104677) (ChainAt.cons partW632k21h21_12 (chainW632k21h21_13)) (ChainAt.cons partW632k21h21_36 (chainW632k21h21_37))

private theorem partW632k21h21_53 : entry false policyW632k21h21 21 21 165525 159503 5 1493771 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_54 : entry false policyW632k21h21 21 21 159503 154992 5 1447841 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_55 : entry false policyW632k21h21 21 21 154992 151708 5 1412039 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_56 : entry false policyW632k21h21 21 21 151708 149586 5 1385141 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_57 : entry false policyW632k21h21 21 21 149586 148084 5 1367351 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_58 : entry false policyW632k21h21 21 21 148084 147020 5 1354555 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_59 : entry false policyW632k21h21 21 21 147020 146204 5 1345385 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_60 : entry false policyW632k21h21 21 21 146204 145685 5 1338287 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_61 : entry false policyW632k21h21 21 21 145685 145359 5 1333745 209354 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_63 : entry false policyW632k21h21 21 21 145359 141740 5 1330881 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_64 : entry false policyW632k21h21 21 21 141740 139912 5 1298451 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_65 : entry false policyW632k21h21 21 21 139912 138897 5 1281605 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_66 : entry false policyW632k21h21 21 21 138897 138256 5 1272107 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_67 : entry false policyW632k21h21 21 21 138256 137767 5 1266055 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_68 : entry false policyW632k21h21 21 21 137767 137514 5 1261407 209354 281195 = true := by
  decide +kernel

private theorem partW632k21h21_70 : entry false policyW632k21h21 21 21 137514 130325 5 1258992 209354 245274 = true := by
  decide +kernel

private theorem partW632k21h21_71 : entry false policyW632k21h21 21 21 130325 121477 5 1187210 209354 245274 = true := by
  decide +kernel

private theorem partW632k21h21_72 : entry false policyW632k21h21 21 21 121477 110036 5 1088330 209354 245274 = true := by
  decide +kernel

private theorem partW632k21h21_73 : entry false policyW632k21h21 21 21 110036 94470 5 932850 209354 245274 = true := by
  decide +kernel

private theorem partW632k21h21_74 : entry false policyW632k21h21 21 21 94470 66632 5 531474 209354 245274 = true := by
  decide +kernel

private theorem chainW632k21h21_75 : ChainAt false policyW632k21h21 21 21 66632 209354 245274 :=
  ChainAt.close (by decide +kernel : min 245274 (Maple.exteriorCost 66632) < 209354)

private theorem chainW632k21h21_73 : ChainAt false policyW632k21h21 21 21 110036 209354 245274 :=
  ChainAt.cons partW632k21h21_73 (ChainAt.cons partW632k21h21_74 (chainW632k21h21_75))

private theorem partW632k21h21_76 : entry false policyW632k21h21 21 21 137514 134966 5 1185609 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_77 : entry false policyW632k21h21 21 21 134966 132761 5 1155490 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_78 : entry false policyW632k21h21 21 21 132761 129751 5 1128274 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_79 : entry false policyW632k21h21 21 21 129751 125443 5 1089116 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_80 : entry false policyW632k21h21 21 21 125443 119091 5 1028102 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_81 : entry false policyW632k21h21 21 21 119091 108979 5 922586 245274 281195 = true := by
  decide +kernel

private theorem partW632k21h21_82 : entry false policyW632k21h21 21 21 108979 84745 5 642442 245274 281195 = true := by
  decide +kernel

private theorem chainW632k21h21_83 : ChainAt false policyW632k21h21 21 21 84745 245274 281195 :=
  ChainAt.close (by decide +kernel : min 281195 (Maple.exteriorCost 84745) < 245274)

private theorem chainW632k21h21_79 : ChainAt false policyW632k21h21 21 21 129751 245274 281195 :=
  ChainAt.cons partW632k21h21_79 (ChainAt.cons partW632k21h21_80 (ChainAt.cons partW632k21h21_81 (ChainAt.cons partW632k21h21_82 (chainW632k21h21_83))))

private theorem chainW632k21h21_69 : ChainAt false policyW632k21h21 21 21 137514 209354 281195 :=
  ChainAt.split (mid:=245274) (ChainAt.cons partW632k21h21_70 (ChainAt.cons partW632k21h21_71 (ChainAt.cons partW632k21h21_72 (chainW632k21h21_73)))) (ChainAt.cons partW632k21h21_76 (ChainAt.cons partW632k21h21_77 (ChainAt.cons partW632k21h21_78 (chainW632k21h21_79))))

private theorem partW632k21h21_84 : entry false policyW632k21h21 21 21 145359 140743 5 1192063 281195 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_85 : entry false policyW632k21h21 21 21 140743 136845 5 1130047 281195 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_86 : entry false policyW632k21h21 21 21 136845 132943 5 1071797 281195 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_87 : entry false policyW632k21h21 21 21 132943 127703 5 1005830 281195 1000000 = true := by
  decide +kernel

private theorem partW632k21h21_88 : entry false policyW632k21h21 21 21 127703 118263 5 897210 281195 1000000 = true := by
  decide +kernel

private theorem chainW632k21h21_89 : ChainAt false policyW632k21h21 21 21 118263 281195 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 118263) < 281195)

private theorem chainW632k21h21_62 : ChainAt false policyW632k21h21 21 21 145359 209354 1000000 :=
  ChainAt.split (mid:=281195) (ChainAt.cons partW632k21h21_63 (ChainAt.cons partW632k21h21_64 (ChainAt.cons partW632k21h21_65 (ChainAt.cons partW632k21h21_66 (ChainAt.cons partW632k21h21_67 (ChainAt.cons partW632k21h21_68 (chainW632k21h21_69))))))) (ChainAt.cons partW632k21h21_84 (ChainAt.cons partW632k21h21_85 (ChainAt.cons partW632k21h21_86 (ChainAt.cons partW632k21h21_87 (ChainAt.cons partW632k21h21_88 (chainW632k21h21_89))))))

private theorem chainW632k21h21_59 : ChainAt false policyW632k21h21 21 21 147020 209354 1000000 :=
  ChainAt.cons partW632k21h21_59 (ChainAt.cons partW632k21h21_60 (ChainAt.cons partW632k21h21_61 (chainW632k21h21_62)))

private theorem chainW632k21h21_6 : ChainAt false policyW632k21h21 21 21 165525 0 1000000 :=
  ChainAt.split (mid:=209354) (ChainAt.cons partW632k21h21_7 (ChainAt.cons partW632k21h21_8 (ChainAt.cons partW632k21h21_9 (ChainAt.cons partW632k21h21_10 (chainW632k21h21_11))))) (ChainAt.cons partW632k21h21_53 (ChainAt.cons partW632k21h21_54 (ChainAt.cons partW632k21h21_55 (ChainAt.cons partW632k21h21_56 (ChainAt.cons partW632k21h21_57 (ChainAt.cons partW632k21h21_58 (chainW632k21h21_59)))))))

private theorem coverW632k21h21 : Covers false policyW632k21h21 21 21 :=
  ChainAt.cons partW632k21h21_0 (ChainAt.cons partW632k21h21_1 (ChainAt.cons partW632k21h21_2 (ChainAt.cons partW632k21h21_3 (ChainAt.cons partW632k21h21_4 (ChainAt.cons partW632k21h21_5 (chainW632k21h21_6))))))

theorem rangeW632k21h21 : Section false 632 660 21 21 :=
  section_of (p:=11269) (u:=100352) (P:=43090) coverW632k21h21 tollW632k21h21 gainW632k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
