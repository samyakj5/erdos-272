module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 603, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k20h20 : Mid.Policy := ⟨575, 603, 8, 5, 11550, 100263, false⟩

private theorem gainP575k20h20 : WorstPoint.Gram.checkGain false 20 39603 575 29 = true := by
  decide +kernel

private theorem tollP575k20h20 : WorstPoint.crestToll policyP575k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k20h20_0 : entry false policyP575k20h20 20 20 254000 188725 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_1 : entry false policyP575k20h20 20 20 188725 179132 5 1741211 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_2 : entry false policyP575k20h20 20 20 179132 172686 5 1696471 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_3 : entry false policyP575k20h20 20 20 172686 169567 5 1665733 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_4 : entry false policyP575k20h20 20 20 169567 168086 5 1650653 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_5 : entry false policyP575k20h20 20 20 168086 167308 5 1643443 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_6 : entry false policyP575k20h20 20 20 167308 166947 5 1639645 0 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_8 : entry false policyP575k20h20 20 20 166947 156022 5 1637877 0 211811 = true := by
  decide +kernel

private theorem partP575k20h20_9 : entry false policyP575k20h20 20 20 156022 152167 5 1583497 0 211811 = true := by
  decide +kernel

private theorem partP575k20h20_10 : entry false policyP575k20h20 20 20 152167 150868 5 1563855 0 211811 = true := by
  decide +kernel

private theorem partP575k20h20_11 : entry false policyP575k20h20 20 20 150868 150214 5 1557181 0 211811 = true := by
  decide +kernel

private theorem partP575k20h20_13 : entry false policyP575k20h20 20 20 150214 143179 5 1553811 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_14 : entry false policyP575k20h20 20 20 143179 140352 5 1517073 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_15 : entry false policyP575k20h20 20 20 140352 138520 5 442391944444 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_16 : entry false policyP575k20h20 20 20 138520 136725 5 448991941232 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_17 : entry false policyP575k20h20 20 20 136725 134748 5 455475938038 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_18 : entry false policyP575k20h20 20 20 134748 132714 5 462639934470 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_19 : entry false policyP575k20h20 20 20 132714 130719 5 470035930742 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_20 : entry false policyP575k20h20 20 20 130719 128712 5 477313927026 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_21 : entry false policyP575k20h20 20 20 128712 126677 5 484659923228 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_22 : entry false policyP575k20h20 20 20 126677 124411 5 492131919310 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_23 : entry false policyP575k20h20 20 20 124411 120038 5 500485914872 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_24 : entry false policyP575k20h20 20 20 120038 114410 5 516695906066 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_25 : entry false policyP575k20h20 20 20 114410 107084 5 537739894230 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_26 : entry false policyP575k20h20 20 20 107084 98781 5 565449877906 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_27 : entry false policyP575k20h20 20 20 98781 89567 5 597303857990 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_28 : entry false policyP575k20h20 20 20 89567 79495 5 633235833854 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_29 : entry false policyP575k20h20 20 20 79495 68193 5 1131306 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_30 : entry false policyP575k20h20 20 20 68193 53488 5 1048062 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_31 : entry false policyP575k20h20 20 20 53488 34263 4 928610 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_32 : entry false policyP575k20h20 20 20 34263 3571 4 743922 0 105905 = true := by
  decide +kernel

private theorem partP575k20h20_33 : entry false policyP575k20h20 20 20 3571 0 2 242542 0 105905 = true := by
  decide +kernel

private theorem chainP575k20h20_27 : ChainAt false policyP575k20h20 20 20 98781 0 105905 :=
  ChainAt.cons partP575k20h20_27 (ChainAt.cons partP575k20h20_28 (ChainAt.cons partP575k20h20_29 (ChainAt.cons partP575k20h20_30 (ChainAt.cons partP575k20h20_31 (ChainAt.cons partP575k20h20_32 (ChainAt.endAt partP575k20h20_33))))))

private theorem chainP575k20h20_13 : ChainAt false policyP575k20h20 20 20 150214 0 105905 :=
  ChainAt.cons partP575k20h20_13 (ChainAt.cons partP575k20h20_14 (ChainAt.cons partP575k20h20_15 (ChainAt.cons partP575k20h20_16 (ChainAt.cons partP575k20h20_17 (ChainAt.cons partP575k20h20_18 (ChainAt.cons partP575k20h20_19 (ChainAt.cons partP575k20h20_20 (ChainAt.cons partP575k20h20_21 (ChainAt.cons partP575k20h20_22 (ChainAt.cons partP575k20h20_23 (ChainAt.cons partP575k20h20_24 (ChainAt.cons partP575k20h20_25 (ChainAt.cons partP575k20h20_26 (chainP575k20h20_27))))))))))))))

private theorem partP575k20h20_34 : entry false policyP575k20h20 20 20 150214 147136 5 1480647 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_35 : entry false policyP575k20h20 20 20 147136 143209 5 1461035 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_36 : entry false policyP575k20h20 20 20 143209 140520 5 1435555 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_37 : entry false policyP575k20h20 20 20 140520 139124 5 1417795 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_38 : entry false policyP575k20h20 20 20 139124 138397 5 1408473 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_39 : entry false policyP575k20h20 20 20 138397 138013 5 1403587 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_40 : entry false policyP575k20h20 20 20 138013 137523 5 1400999 105905 211811 = true := by
  decide +kernel

private theorem partP575k20h20_42 : entry false policyP575k20h20 20 20 137523 132882 5 71701469388 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_43 : entry false policyP575k20h20 20 20 132882 127900 5 87811453668 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_44 : entry false policyP575k20h20 20 20 127900 122522 5 105233435912 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_45 : entry false policyP575k20h20 20 20 122522 116628 5 124191415604 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_46 : entry false policyP575k20h20 20 20 116628 110009 5 145151391816 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_47 : entry false policyP575k20h20 20 20 110009 102485 5 168925362900 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_48 : entry false policyP575k20h20 20 20 102485 93786 5 196265326672 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_49 : entry false policyP575k20h20 20 20 93786 83826 5 228305279208 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_50 : entry false policyP575k20h20 20 20 83826 72245 5 949378 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_51 : entry false policyP575k20h20 20 20 72245 56378 5 809916 105905 158858 = true := by
  decide +kernel

private theorem partP575k20h20_52 : entry false policyP575k20h20 20 20 56378 28883 5 371896902924 105905 158858 = true := by
  decide +kernel

private theorem chainP575k20h20_53 : ChainAt false policyP575k20h20 20 20 28883 105905 158858 :=
  ChainAt.close (by decide +kernel : min 158858 (Maple.exteriorCost 28883) < 105905)

private theorem chainP575k20h20_48 : ChainAt false policyP575k20h20 20 20 102485 105905 158858 :=
  ChainAt.cons partP575k20h20_48 (ChainAt.cons partP575k20h20_49 (ChainAt.cons partP575k20h20_50 (ChainAt.cons partP575k20h20_51 (ChainAt.cons partP575k20h20_52 (chainP575k20h20_53)))))

private theorem partP575k20h20_54 : entry false policyP575k20h20 20 20 137523 135287 5 1336337 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_55 : entry false policyP575k20h20 20 20 135287 133556 5 1318560 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_56 : entry false policyP575k20h20 20 20 133556 131725 5 1304576 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_57 : entry false policyP575k20h20 20 20 131725 129711 5 1289566 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_58 : entry false policyP575k20h20 20 20 129711 127522 5 1272782 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_59 : entry false policyP575k20h20 20 20 127522 125142 5 1254196 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_60 : entry false policyP575k20h20 20 20 125142 122328 5 1233560 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_61 : entry false policyP575k20h20 20 20 122328 119194 5 1208542 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_62 : entry false policyP575k20h20 20 20 119194 115757 5 1179820 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_63 : entry false policyP575k20h20 20 20 115757 111733 5 1147176 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_64 : entry false policyP575k20h20 20 20 111733 107095 5 1107234 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_65 : entry false policyP575k20h20 20 20 107095 101522 5 1058518 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_66 : entry false policyP575k20h20 20 20 101522 94842 5 995342 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_67 : entry false policyP575k20h20 20 20 94842 85664 5 910762 158858 211811 = true := by
  decide +kernel

private theorem partP575k20h20_68 : entry false policyP575k20h20 20 20 85664 70725 5 69948839174 158858 211811 = true := by
  decide +kernel

private theorem chainP575k20h20_69 : ChainAt false policyP575k20h20 20 20 70725 158858 211811 :=
  ChainAt.close (by decide +kernel : min 211811 (Maple.exteriorCost 70725) < 158858)

private theorem chainP575k20h20_60 : ChainAt false policyP575k20h20 20 20 125142 158858 211811 :=
  ChainAt.cons partP575k20h20_60 (ChainAt.cons partP575k20h20_61 (ChainAt.cons partP575k20h20_62 (ChainAt.cons partP575k20h20_63 (ChainAt.cons partP575k20h20_64 (ChainAt.cons partP575k20h20_65 (ChainAt.cons partP575k20h20_66 (ChainAt.cons partP575k20h20_67 (ChainAt.cons partP575k20h20_68 (chainP575k20h20_69)))))))))

private theorem chainP575k20h20_41 : ChainAt false policyP575k20h20 20 20 137523 105905 211811 :=
  ChainAt.split (mid:=158858) (ChainAt.cons partP575k20h20_42 (ChainAt.cons partP575k20h20_43 (ChainAt.cons partP575k20h20_44 (ChainAt.cons partP575k20h20_45 (ChainAt.cons partP575k20h20_46 (ChainAt.cons partP575k20h20_47 (chainP575k20h20_48))))))) (ChainAt.cons partP575k20h20_54 (ChainAt.cons partP575k20h20_55 (ChainAt.cons partP575k20h20_56 (ChainAt.cons partP575k20h20_57 (ChainAt.cons partP575k20h20_58 (ChainAt.cons partP575k20h20_59 (chainP575k20h20_60)))))))

private theorem chainP575k20h20_34 : ChainAt false policyP575k20h20 20 20 150214 105905 211811 :=
  ChainAt.cons partP575k20h20_34 (ChainAt.cons partP575k20h20_35 (ChainAt.cons partP575k20h20_36 (ChainAt.cons partP575k20h20_37 (ChainAt.cons partP575k20h20_38 (ChainAt.cons partP575k20h20_39 (ChainAt.cons partP575k20h20_40 (chainP575k20h20_41)))))))

private theorem chainP575k20h20_12 : ChainAt false policyP575k20h20 20 20 150214 0 211811 :=
  ChainAt.split (mid:=105905) (chainP575k20h20_13) (chainP575k20h20_34)

private theorem partP575k20h20_70 : entry false policyP575k20h20 20 20 166947 160874 5 1502365 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_71 : entry false policyP575k20h20 20 20 160874 155934 5 1456187 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_72 : entry false policyP575k20h20 20 20 155934 152420 5 1417039 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_73 : entry false policyP575k20h20 20 20 152420 149908 5 1388221 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_74 : entry false policyP575k20h20 20 20 149908 148042 5 1367079 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_75 : entry false policyP575k20h20 20 20 148042 146643 5 1351061 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_76 : entry false policyP575k20h20 20 20 146643 145645 5 1338867 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_77 : entry false policyP575k20h20 20 20 145645 144986 5 1330067 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_78 : entry false policyP575k20h20 20 20 144986 144531 5 1324209 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_79 : entry false policyP575k20h20 20 20 144531 144213 5 1320143 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_80 : entry false policyP575k20h20 20 20 144213 143985 5 1317289 211811 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_82 : entry false policyP575k20h20 20 20 143985 140315 5 1315237 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_83 : entry false policyP575k20h20 20 20 140315 138037 5 1281539 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_84 : entry false policyP575k20h20 20 20 138037 136570 5 1259937 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_85 : entry false policyP575k20h20 20 20 136570 135672 5 1245723 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_86 : entry false policyP575k20h20 20 20 135672 135168 5 1236899 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_87 : entry false policyP575k20h20 20 20 135168 134703 5 1231905 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_88 : entry false policyP575k20h20 20 20 134703 134437 5 1227269 211811 280306 = true := by
  decide +kernel

private theorem partP575k20h20_90 : entry false policyP575k20h20 20 20 134437 131866 5 1224604 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_91 : entry false policyP575k20h20 20 20 131866 128924 5 1198382 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_92 : entry false policyP575k20h20 20 20 128924 125522 5 1167236 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_93 : entry false policyP575k20h20 20 20 125522 121326 5 1129500 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_94 : entry false policyP575k20h20 20 20 121326 116309 5 1079960 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_95 : entry false policyP575k20h20 20 20 116309 110075 5 1015276 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_96 : entry false policyP575k20h20 20 20 110075 101874 5 923286 211811 246058 = true := by
  decide +kernel

private theorem partP575k20h20_97 : entry false policyP575k20h20 20 20 101874 87391 5 766178 211811 246058 = true := by
  decide +kernel

private theorem chainP575k20h20_98 : ChainAt false policyP575k20h20 20 20 87391 211811 246058 :=
  ChainAt.close (by decide +kernel : min 246058 (Maple.exteriorCost 87391) < 211811)

private theorem partP575k20h20_99 : entry false policyP575k20h20 20 20 134437 131340 5 1147323 246058 280306 = true := by
  decide +kernel

private theorem partP575k20h20_100 : entry false policyP575k20h20 20 20 131340 128222 5 1108126 246058 280306 = true := by
  decide +kernel

private theorem partP575k20h20_101 : entry false policyP575k20h20 20 20 128222 124399 5 1065948 246058 280306 = true := by
  decide +kernel

private theorem partP575k20h20_102 : entry false policyP575k20h20 20 20 124399 119200 5 1009532 246058 280306 = true := by
  decide +kernel

private theorem partP575k20h20_103 : entry false policyP575k20h20 20 20 119200 111560 5 920968 246058 280306 = true := by
  decide +kernel

private theorem partP575k20h20_104 : entry false policyP575k20h20 20 20 111560 95963 5 737854 246058 280306 = true := by
  decide +kernel

private theorem chainP575k20h20_105 : ChainAt false policyP575k20h20 20 20 95963 246058 280306 :=
  ChainAt.close (by decide +kernel : min 280306 (Maple.exteriorCost 95963) < 246058)

private theorem chainP575k20h20_89 : ChainAt false policyP575k20h20 20 20 134437 211811 280306 :=
  ChainAt.split (mid:=246058) (ChainAt.cons partP575k20h20_90 (ChainAt.cons partP575k20h20_91 (ChainAt.cons partP575k20h20_92 (ChainAt.cons partP575k20h20_93 (ChainAt.cons partP575k20h20_94 (ChainAt.cons partP575k20h20_95 (ChainAt.cons partP575k20h20_96 (ChainAt.cons partP575k20h20_97 (chainP575k20h20_98))))))))) (ChainAt.cons partP575k20h20_99 (ChainAt.cons partP575k20h20_100 (ChainAt.cons partP575k20h20_101 (ChainAt.cons partP575k20h20_102 (ChainAt.cons partP575k20h20_103 (ChainAt.cons partP575k20h20_104 (chainP575k20h20_105)))))))

private theorem partP575k20h20_106 : entry false policyP575k20h20 20 20 143985 138704 5 1176985 280306 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_107 : entry false policyP575k20h20 20 20 138704 133585 5 1103663 280306 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_108 : entry false policyP575k20h20 20 20 133585 127955 5 1021505 280306 1000000 = true := by
  decide +kernel

private theorem partP575k20h20_109 : entry false policyP575k20h20 20 20 127955 119454 5 909258 280306 1000000 = true := by
  decide +kernel

private theorem chainP575k20h20_110 : ChainAt false policyP575k20h20 20 20 119454 280306 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 119454) < 280306)

private theorem chainP575k20h20_81 : ChainAt false policyP575k20h20 20 20 143985 211811 1000000 :=
  ChainAt.split (mid:=280306) (ChainAt.cons partP575k20h20_82 (ChainAt.cons partP575k20h20_83 (ChainAt.cons partP575k20h20_84 (ChainAt.cons partP575k20h20_85 (ChainAt.cons partP575k20h20_86 (ChainAt.cons partP575k20h20_87 (ChainAt.cons partP575k20h20_88 (chainP575k20h20_89)))))))) (ChainAt.cons partP575k20h20_106 (ChainAt.cons partP575k20h20_107 (ChainAt.cons partP575k20h20_108 (ChainAt.cons partP575k20h20_109 (chainP575k20h20_110)))))

private theorem chainP575k20h20_75 : ChainAt false policyP575k20h20 20 20 148042 211811 1000000 :=
  ChainAt.cons partP575k20h20_75 (ChainAt.cons partP575k20h20_76 (ChainAt.cons partP575k20h20_77 (ChainAt.cons partP575k20h20_78 (ChainAt.cons partP575k20h20_79 (ChainAt.cons partP575k20h20_80 (chainP575k20h20_81))))))

private theorem chainP575k20h20_7 : ChainAt false policyP575k20h20 20 20 166947 0 1000000 :=
  ChainAt.split (mid:=211811) (ChainAt.cons partP575k20h20_8 (ChainAt.cons partP575k20h20_9 (ChainAt.cons partP575k20h20_10 (ChainAt.cons partP575k20h20_11 (chainP575k20h20_12))))) (ChainAt.cons partP575k20h20_70 (ChainAt.cons partP575k20h20_71 (ChainAt.cons partP575k20h20_72 (ChainAt.cons partP575k20h20_73 (ChainAt.cons partP575k20h20_74 (chainP575k20h20_75))))))

private theorem coverP575k20h20 : Covers false policyP575k20h20 20 20 :=
  ChainAt.cons partP575k20h20_0 (ChainAt.cons partP575k20h20_1 (ChainAt.cons partP575k20h20_2 (ChainAt.cons partP575k20h20_3 (ChainAt.cons partP575k20h20_4 (ChainAt.cons partP575k20h20_5 (ChainAt.cons partP575k20h20_6 (chainP575k20h20_7)))))))

theorem rangeP575k20h20 : Section false 575 603 20 20 :=
  section_of (p:=11550) (u:=100263) (P:=39603) coverP575k20h20 tollP575k20h20 gainP575k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
