module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 575 to 582, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP575k19h19 : Mid.Policy := ⟨575, 582, 8, 5, 10934, 100102, false⟩

private theorem gainP575k19h19 : WorstPoint.Gram.checkGain false 19 38030 575 8 = true := by
  decide +kernel

private theorem tollP575k19h19 : WorstPoint.crestToll policyP575k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP575k19h19_0 : entry false policyP575k19h19 19 19 254000 177902 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_1 : entry false policyP575k19h19 19 19 177902 162126 4 1690649 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_2 : entry false policyP575k19h19 19 19 162126 155088 4 1614107 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_3 : entry false policyP575k19h19 19 19 155088 151616 5 1578761 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_4 : entry false policyP575k19h19 19 19 151616 149843 5 1561027 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_5 : entry false policyP575k19h19 19 19 149843 148739 5 1551895 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_6 : entry false policyP575k19h19 19 19 148739 148220 5 1546179 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_7 : entry false policyP575k19h19 19 19 148220 147981 5 1543487 0 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_9 : entry false policyP575k19h19 19 19 147981 138183 5 1542243 0 180596 = true := by
  decide +kernel

private theorem partP575k19h19_10 : entry false policyP575k19h19 19 19 138183 134103 5 1490431 0 180596 = true := by
  decide +kernel

private theorem partP575k19h19_11 : entry false policyP575k19h19 19 19 134103 132609 5 1468315 0 180596 = true := by
  decide +kernel

private theorem partP575k19h19_12 : entry false policyP575k19h19 19 19 132609 131902 5 1460133 0 180596 = true := by
  decide +kernel

private theorem partP575k19h19_13 : entry false policyP575k19h19 19 19 131902 131510 5 1456245 0 180596 = true := by
  decide +kernel

private theorem partP575k19h19_15 : entry false policyP575k19h19 19 19 131510 124632 5 1454085 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_16 : entry false policyP575k19h19 19 19 124632 119932 5 1415643 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_17 : entry false policyP575k19h19 19 19 119932 116284 5 1388759 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_18 : entry false policyP575k19h19 19 19 116284 113542 5 1367529 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_19 : entry false policyP575k19h19 19 19 113542 111768 5 1351351 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_20 : entry false policyP575k19h19 19 19 111768 110811 5 1340781 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_21 : entry false policyP575k19h19 19 19 110811 110236 5 562987898028 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_22 : entry false policyP575k19h19 19 19 110236 109565 5 565175896758 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_23 : entry false policyP575k19h19 19 19 109565 108816 5 567731895266 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_24 : entry false policyP575k19h19 19 19 108816 107904 5 570589893590 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_25 : entry false policyP575k19h19 19 19 107904 106658 5 574071891530 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_26 : entry false policyP575k19h19 19 19 106658 105129 5 578841888692 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_27 : entry false policyP575k19h19 19 19 105129 103329 5 584707885162 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_28 : entry false policyP575k19h19 19 19 103329 101267 5 591635880938 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_29 : entry false policyP575k19h19 19 19 101267 98896 5 599601876010 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_30 : entry false policyP575k19h19 19 19 98896 96030 5 608797870216 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_31 : entry false policyP575k19h19 19 19 96030 92730 5 619969863028 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_32 : entry false policyP575k19h19 19 19 92730 88964 5 632909854484 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_33 : entry false policyP575k19h19 19 19 88964 84521 5 647777844360 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_34 : entry false policyP575k19h19 19 19 84521 79477 5 665461831870 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_35 : entry false policyP575k19h19 19 19 79477 73572 5 685727816904 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_36 : entry false policyP575k19h19 19 19 73572 66626 4 1088478 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_37 : entry false policyP575k19h19 19 19 66626 56882 4 1035992 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_38 : entry false policyP575k19h19 19 19 56882 43206 4 957508 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_39 : entry false policyP575k19h19 19 19 43206 23662 4 834954 0 90298 = true := by
  decide +kernel

private theorem partP575k19h19_40 : entry false policyP575k19h19 19 19 23662 0 3 618810 0 90298 = true := by
  decide +kernel

private theorem chainP575k19h19_27 : ChainAt false policyP575k19h19 19 19 105129 0 90298 :=
  ChainAt.cons partP575k19h19_27 (ChainAt.cons partP575k19h19_28 (ChainAt.cons partP575k19h19_29 (ChainAt.cons partP575k19h19_30 (ChainAt.cons partP575k19h19_31 (ChainAt.cons partP575k19h19_32 (ChainAt.cons partP575k19h19_33 (ChainAt.cons partP575k19h19_34 (ChainAt.cons partP575k19h19_35 (ChainAt.cons partP575k19h19_36 (ChainAt.cons partP575k19h19_37 (ChainAt.cons partP575k19h19_38 (ChainAt.cons partP575k19h19_39 (ChainAt.endAt partP575k19h19_40)))))))))))))

private theorem partP575k19h19_41 : entry false policyP575k19h19 19 19 131510 123896 5 1373389 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_42 : entry false policyP575k19h19 19 19 123896 119804 5 1321019 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_43 : entry false policyP575k19h19 19 19 119804 117401 5 1291851 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_44 : entry false policyP575k19h19 19 19 117401 115934 5 1274359 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_45 : entry false policyP575k19h19 19 19 115934 114950 5 1263541 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_46 : entry false policyP575k19h19 19 19 114950 114401 5 1256223 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_47 : entry false policyP575k19h19 19 19 114401 114062 5 1252119 90298 180596 = true := by
  decide +kernel

private theorem partP575k19h19_49 : entry false policyP575k19h19 19 19 114062 111290 5 1249577 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_50 : entry false policyP575k19h19 19 19 111290 109717 5 1228555 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_51 : entry false policyP575k19h19 19 19 109717 108809 5 1216437 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_52 : entry false policyP575k19h19 19 19 108809 108145 5 240321449696 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_53 : entry false policyP575k19h19 19 19 108145 107262 5 242751446930 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_54 : entry false policyP575k19h19 19 19 107262 106191 5 245991443222 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_55 : entry false policyP575k19h19 19 19 106191 104922 5 249925438664 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_56 : entry false policyP575k19h19 19 19 104922 103379 5 254595433178 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_57 : entry false policyP575k19h19 19 19 103379 101527 5 260287426378 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_58 : entry false policyP575k19h19 19 19 101527 99333 5 267139418024 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_59 : entry false policyP575k19h19 19 19 99333 96733 5 275285407842 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_60 : entry false policyP575k19h19 19 19 96733 93579 5 284979395346 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_61 : entry false policyP575k19h19 19 19 93579 89818 5 296797379510 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_62 : entry false policyP575k19h19 19 19 89818 85173 5 310977359560 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_63 : entry false policyP575k19h19 19 19 85173 79611 5 328621333092 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_64 : entry false policyP575k19h19 19 19 79611 72814 5 349945298254 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_65 : entry false policyP575k19h19 19 19 72814 64375 5 873494 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_66 : entry false policyP575k19h19 19 19 64375 52223 5 767400 90298 135447 = true := by
  decide +kernel

private theorem partP575k19h19_67 : entry false policyP575k19h19 19 19 52223 30857 5 565944 90298 135447 = true := by
  decide +kernel

private theorem chainP575k19h19_68 : ChainAt false policyP575k19h19 19 19 30857 90298 135447 :=
  ChainAt.close (by decide +kernel : min 135447 (Maple.exteriorCost 30857) < 90298)

private theorem chainP575k19h19_67 : ChainAt false policyP575k19h19 19 19 52223 90298 135447 :=
  ChainAt.cons partP575k19h19_67 (chainP575k19h19_68)

private theorem chainP575k19h19_53 : ChainAt false policyP575k19h19 19 19 108145 90298 135447 :=
  ChainAt.cons partP575k19h19_53 (ChainAt.cons partP575k19h19_54 (ChainAt.cons partP575k19h19_55 (ChainAt.cons partP575k19h19_56 (ChainAt.cons partP575k19h19_57 (ChainAt.cons partP575k19h19_58 (ChainAt.cons partP575k19h19_59 (ChainAt.cons partP575k19h19_60 (ChainAt.cons partP575k19h19_61 (ChainAt.cons partP575k19h19_62 (ChainAt.cons partP575k19h19_63 (ChainAt.cons partP575k19h19_64 (ChainAt.cons partP575k19h19_65 (ChainAt.cons partP575k19h19_66 (chainP575k19h19_67))))))))))))))

private theorem partP575k19h19_69 : entry false policyP575k19h19 19 19 114062 111634 5 1177069 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_70 : entry false policyP575k19h19 19 19 111634 110116 5 1155287 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_71 : entry false policyP575k19h19 19 19 110116 109158 5 1141391 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_72 : entry false policyP575k19h19 19 19 109158 108591 5 1132505 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_73 : entry false policyP575k19h19 19 19 108591 108211 5 1127203 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_74 : entry false policyP575k19h19 19 19 108211 107856 5 1123631 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_75 : entry false policyP575k19h19 19 19 107856 107632 5 1120281 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_76 : entry false policyP575k19h19 19 19 107632 107362 5 1118159 135447 180596 = true := by
  decide +kernel

private theorem partP575k19h19_78 : entry false policyP575k19h19 19 19 107362 105330 5 84777200370 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_79 : entry false policyP575k19h19 19 19 105330 102767 5 92109188150 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_80 : entry false policyP575k19h19 19 19 102767 99586 5 101393172088 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_81 : entry false policyP575k19h19 19 19 99586 95618 5 112969151038 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_82 : entry false policyP575k19h19 19 19 95618 90561 5 127495122798 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_83 : entry false policyP575k19h19 19 19 90561 84104 5 146151082962 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_84 : entry false policyP575k19h19 19 19 84104 75651 5 170207023810 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_85 : entry false policyP575k19h19 19 19 75651 64020 5 202114923982 135447 158021 = true := by
  decide +kernel

private theorem partP575k19h19_86 : entry false policyP575k19h19 19 19 64020 39690 5 246826640090 135447 158021 = true := by
  decide +kernel

private theorem chainP575k19h19_87 : ChainAt false policyP575k19h19 19 19 39690 135447 158021 :=
  ChainAt.close (by decide +kernel : min 158021 (Maple.exteriorCost 39690) < 135447)

private theorem partP575k19h19_88 : entry false policyP575k19h19 19 19 107362 105199 5 1063535 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_89 : entry false policyP575k19h19 19 19 105199 103537 5 13127053026 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_90 : entry false policyP575k19h19 19 19 103537 101387 5 19093040290 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_91 : entry false policyP575k19h19 19 19 101387 98691 5 26831023070 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_92 : entry false policyP575k19h19 19 19 98691 95150 5 36575000154 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_93 : entry false policyP575k19h19 19 19 95150 90493 5 49438967418 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_94 : entry false policyP575k19h19 19 19 90493 84240 5 66470918566 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_95 : entry false policyP575k19h19 19 19 84240 75379 5 89552837538 158021 180596 = true := by
  decide +kernel

private theorem partP575k19h19_96 : entry false policyP575k19h19 19 19 75379 57159 5 122690646642 158021 180596 = true := by
  decide +kernel

private theorem chainP575k19h19_97 : ChainAt false policyP575k19h19 19 19 57159 158021 180596 :=
  ChainAt.close (by decide +kernel : min 180596 (Maple.exteriorCost 57159) < 158021)

private theorem chainP575k19h19_77 : ChainAt false policyP575k19h19 19 19 107362 135447 180596 :=
  ChainAt.split (mid:=158021) (ChainAt.cons partP575k19h19_78 (ChainAt.cons partP575k19h19_79 (ChainAt.cons partP575k19h19_80 (ChainAt.cons partP575k19h19_81 (ChainAt.cons partP575k19h19_82 (ChainAt.cons partP575k19h19_83 (ChainAt.cons partP575k19h19_84 (ChainAt.cons partP575k19h19_85 (ChainAt.cons partP575k19h19_86 (chainP575k19h19_87)))))))))) (ChainAt.cons partP575k19h19_88 (ChainAt.cons partP575k19h19_89 (ChainAt.cons partP575k19h19_90 (ChainAt.cons partP575k19h19_91 (ChainAt.cons partP575k19h19_92 (ChainAt.cons partP575k19h19_93 (ChainAt.cons partP575k19h19_94 (ChainAt.cons partP575k19h19_95 (ChainAt.cons partP575k19h19_96 (chainP575k19h19_97))))))))))

private theorem chainP575k19h19_73 : ChainAt false policyP575k19h19 19 19 108591 135447 180596 :=
  ChainAt.cons partP575k19h19_73 (ChainAt.cons partP575k19h19_74 (ChainAt.cons partP575k19h19_75 (ChainAt.cons partP575k19h19_76 (chainP575k19h19_77))))

private theorem chainP575k19h19_48 : ChainAt false policyP575k19h19 19 19 114062 90298 180596 :=
  ChainAt.split (mid:=135447) (ChainAt.cons partP575k19h19_49 (ChainAt.cons partP575k19h19_50 (ChainAt.cons partP575k19h19_51 (ChainAt.cons partP575k19h19_52 (chainP575k19h19_53))))) (ChainAt.cons partP575k19h19_69 (ChainAt.cons partP575k19h19_70 (ChainAt.cons partP575k19h19_71 (ChainAt.cons partP575k19h19_72 (chainP575k19h19_73)))))

private theorem chainP575k19h19_14 : ChainAt false policyP575k19h19 19 19 131510 0 180596 :=
  ChainAt.split (mid:=90298) (ChainAt.cons partP575k19h19_15 (ChainAt.cons partP575k19h19_16 (ChainAt.cons partP575k19h19_17 (ChainAt.cons partP575k19h19_18 (ChainAt.cons partP575k19h19_19 (ChainAt.cons partP575k19h19_20 (ChainAt.cons partP575k19h19_21 (ChainAt.cons partP575k19h19_22 (ChainAt.cons partP575k19h19_23 (ChainAt.cons partP575k19h19_24 (ChainAt.cons partP575k19h19_25 (ChainAt.cons partP575k19h19_26 (chainP575k19h19_27))))))))))))) (ChainAt.cons partP575k19h19_41 (ChainAt.cons partP575k19h19_42 (ChainAt.cons partP575k19h19_43 (ChainAt.cons partP575k19h19_44 (ChainAt.cons partP575k19h19_45 (ChainAt.cons partP575k19h19_46 (ChainAt.cons partP575k19h19_47 (chainP575k19h19_48))))))))

private theorem chainP575k19h19_13 : ChainAt false policyP575k19h19 19 19 131902 0 180596 :=
  ChainAt.cons partP575k19h19_13 (chainP575k19h19_14)

private theorem partP575k19h19_98 : entry false policyP575k19h19 19 19 147981 139159 5 1391051 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_99 : entry false policyP575k19h19 19 19 139159 132483 5 1319815 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_100 : entry false policyP575k19h19 19 19 132483 127689 5 1262155 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_101 : entry false policyP575k19h19 19 19 127689 123834 5 1218353 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_102 : entry false policyP575k19h19 19 19 123834 120803 5 1181427 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_103 : entry false policyP575k19h19 19 19 120803 118399 5 1151177 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_104 : entry false policyP575k19h19 19 19 118399 116191 5 1126331 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_105 : entry false policyP575k19h19 19 19 116191 114472 5 1102775 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_106 : entry false policyP575k19h19 19 19 114472 112890 5 1083901 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_107 : entry false policyP575k19h19 19 19 112890 111547 5 1066083 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_108 : entry false policyP575k19h19 19 19 111547 110403 5 1050593 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_109 : entry false policyP575k19h19 19 19 110403 109474 5 1037117 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_110 : entry false policyP575k19h19 19 19 109474 108667 5 1025973 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_111 : entry false policyP575k19h19 19 19 108667 107953 5 1016137 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_112 : entry false policyP575k19h19 19 19 107953 107152 5 1007307 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_113 : entry false policyP575k19h19 19 19 107152 106285 5 997257 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_114 : entry false policyP575k19h19 19 19 106285 105524 5 986195 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_115 : entry false policyP575k19h19 19 19 105524 104782 5 976321 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_116 : entry false policyP575k19h19 19 19 104782 104097 5 966537 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_117 : entry false policyP575k19h19 19 19 104097 103453 5 957363 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_118 : entry false policyP575k19h19 19 19 103453 102847 5 948605 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_119 : entry false policyP575k19h19 19 19 102847 102261 5 940241 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_120 : entry false policyP575k19h19 19 19 102261 101700 5 932037 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_121 : entry false policyP575k19h19 19 19 101700 101177 5 924071 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_122 : entry false policyP575k19h19 19 19 101177 100632 5 916541 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_123 : entry false policyP575k19h19 19 19 100632 100138 5 908583 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_124 : entry false policyP575k19h19 19 19 100138 99608 5 901267 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_125 : entry false policyP575k19h19 19 19 99608 99094 5 893305 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_126 : entry false policyP575k19h19 19 19 99094 98359 5 885469 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_127 : entry false policyP575k19h19 19 19 98359 97472 5 874052 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_128 : entry false policyP575k19h19 19 19 97472 95960 5 859924 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_129 : entry false policyP575k19h19 19 19 95960 93262 5 834864 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_130 : entry false policyP575k19h19 19 19 93262 88169 5 786466 180596 1000000 = true := by
  decide +kernel

private theorem partP575k19h19_131 : entry false policyP575k19h19 19 19 88169 77542 5 675180 180596 1000000 = true := by
  decide +kernel

private theorem chainP575k19h19_132 : ChainAt false policyP575k19h19 19 19 77542 180596 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 77542) < 180596)

private theorem chainP575k19h19_130 : ChainAt false policyP575k19h19 19 19 93262 180596 1000000 :=
  ChainAt.cons partP575k19h19_130 (ChainAt.cons partP575k19h19_131 (chainP575k19h19_132))

private theorem chainP575k19h19_116 : ChainAt false policyP575k19h19 19 19 104782 180596 1000000 :=
  ChainAt.cons partP575k19h19_116 (ChainAt.cons partP575k19h19_117 (ChainAt.cons partP575k19h19_118 (ChainAt.cons partP575k19h19_119 (ChainAt.cons partP575k19h19_120 (ChainAt.cons partP575k19h19_121 (ChainAt.cons partP575k19h19_122 (ChainAt.cons partP575k19h19_123 (ChainAt.cons partP575k19h19_124 (ChainAt.cons partP575k19h19_125 (ChainAt.cons partP575k19h19_126 (ChainAt.cons partP575k19h19_127 (ChainAt.cons partP575k19h19_128 (ChainAt.cons partP575k19h19_129 (chainP575k19h19_130))))))))))))))

private theorem chainP575k19h19_102 : ChainAt false policyP575k19h19 19 19 123834 180596 1000000 :=
  ChainAt.cons partP575k19h19_102 (ChainAt.cons partP575k19h19_103 (ChainAt.cons partP575k19h19_104 (ChainAt.cons partP575k19h19_105 (ChainAt.cons partP575k19h19_106 (ChainAt.cons partP575k19h19_107 (ChainAt.cons partP575k19h19_108 (ChainAt.cons partP575k19h19_109 (ChainAt.cons partP575k19h19_110 (ChainAt.cons partP575k19h19_111 (ChainAt.cons partP575k19h19_112 (ChainAt.cons partP575k19h19_113 (ChainAt.cons partP575k19h19_114 (ChainAt.cons partP575k19h19_115 (chainP575k19h19_116))))))))))))))

private theorem chainP575k19h19_8 : ChainAt false policyP575k19h19 19 19 147981 0 1000000 :=
  ChainAt.split (mid:=180596) (ChainAt.cons partP575k19h19_9 (ChainAt.cons partP575k19h19_10 (ChainAt.cons partP575k19h19_11 (ChainAt.cons partP575k19h19_12 (chainP575k19h19_13))))) (ChainAt.cons partP575k19h19_98 (ChainAt.cons partP575k19h19_99 (ChainAt.cons partP575k19h19_100 (ChainAt.cons partP575k19h19_101 (chainP575k19h19_102)))))

private theorem coverP575k19h19 : Covers false policyP575k19h19 19 19 :=
  ChainAt.cons partP575k19h19_0 (ChainAt.cons partP575k19h19_1 (ChainAt.cons partP575k19h19_2 (ChainAt.cons partP575k19h19_3 (ChainAt.cons partP575k19h19_4 (ChainAt.cons partP575k19h19_5 (ChainAt.cons partP575k19h19_6 (ChainAt.cons partP575k19h19_7 (chainP575k19h19_8))))))))

theorem rangeP575k19h19 : Section false 575 582 19 19 :=
  section_of (p:=10934) (u:=100102) (P:=38030) coverP575k19h19 tollP575k19h19 gainP575k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
