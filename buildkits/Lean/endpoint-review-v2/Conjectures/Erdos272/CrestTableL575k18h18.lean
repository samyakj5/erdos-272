module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 578, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k18h18 : Mid.Policy := ⟨575, 578, 8, 5, 10368, 103527, false⟩

private theorem gainL575k18h18 : WorstPoint.Gram.checkGain true 17 41973 575 4 = true := by
  decide +kernel

private theorem tollL575k18h18 : WorstPoint.crestToll policyL575k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k18h18_0 : entry false policyL575k18h18 18 18 254000 167605 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_1 : entry false policyL575k18h18 18 18 167605 152668 4 1641095 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_2 : entry false policyL575k18h18 18 18 152668 145391 4 1566423 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_3 : entry false policyL575k18h18 18 18 145391 141601 4 1528719 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_4 : entry false policyL575k18h18 18 18 141601 139846 4 1508709 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_5 : entry false policyL575k18h18 18 18 139846 139071 4 1499351 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_6 : entry false policyL575k18h18 18 18 139071 138739 4 1495201 0 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_8 : entry false policyL575k18h18 18 18 138739 129674 4 1493419 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_9 : entry false policyL575k18h18 18 18 129674 126246 4 1443923 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_10 : entry false policyL575k18h18 18 18 126246 124867 5 1424757 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_11 : entry false policyL575k18h18 18 18 124867 121029 4 1416973 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_12 : entry false policyL575k18h18 18 18 121029 117859 5 1395081 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_13 : entry false policyL575k18h18 18 18 117859 115321 5 1376735 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_14 : entry false policyL575k18h18 18 18 115321 113576 5 1361869 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_15 : entry false policyL575k18h18 18 18 113576 112562 5 1351553 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_16 : entry false policyL575k18h18 18 18 112562 111932 5 1345523 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_17 : entry false policyL575k18h18 18 18 111932 111580 5 1341761 0 166442 = true := by
  decide +kernel

private theorem partL575k18h18_19 : entry false policyL575k18h18 18 18 111580 106642 5 1339655 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_20 : entry false policyL575k18h18 18 18 106642 103560 5 1309755 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_21 : entry false policyL575k18h18 18 18 103560 101899 5 1290741 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_22 : entry false policyL575k18h18 18 18 101899 100922 5 1280377 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_23 : entry false policyL575k18h18 18 18 100922 100194 5 1274241 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_24 : entry false policyL575k18h18 18 18 100194 99801 5 1269649 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_25 : entry false policyL575k18h18 18 18 99801 99529 5 1267163 0 83221 = true := by
  decide +kernel

private theorem partL575k18h18_27 : entry false policyL575k18h18 18 18 99529 96485 5 1265441 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_28 : entry false policyL575k18h18 18 18 96485 93031 4 670399916390 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_29 : entry false policyL575k18h18 18 18 93031 88428 4 684289907838 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_30 : entry false policyL575k18h18 18 18 88428 82334 4 702953895936 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_31 : entry false policyL575k18h18 18 18 82334 74246 4 727939879206 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_32 : entry false policyL575k18h18 18 18 74246 63577 4 761605855040 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_33 : entry false policyL575k18h18 18 18 63577 49436 4 806947819036 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_34 : entry false policyL575k18h18 18 18 49436 30672 4 868807761686 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_35 : entry false policyL575k18h18 18 18 30672 1033 4 704048 0 41610 = true := by
  decide +kernel

private theorem partL575k18h18_36 : entry false policyL575k18h18 18 18 1033 0 2 132072 0 41610 = true := by
  decide +kernel

private theorem chainL575k18h18_27 : ChainAt false policyL575k18h18 18 18 99529 0 41610 :=
  ChainAt.cons partL575k18h18_27 (ChainAt.cons partL575k18h18_28 (ChainAt.cons partL575k18h18_29 (ChainAt.cons partL575k18h18_30 (ChainAt.cons partL575k18h18_31 (ChainAt.cons partL575k18h18_32 (ChainAt.cons partL575k18h18_33 (ChainAt.cons partL575k18h18_34 (ChainAt.cons partL575k18h18_35 (ChainAt.endAt partL575k18h18_36)))))))))

private theorem partL575k18h18_37 : entry false policyL575k18h18 18 18 99529 97573 5 1212125 41610 83221 = true := by
  decide +kernel

private theorem partL575k18h18_38 : entry false policyL575k18h18 18 18 97573 96372 5 1198133 41610 83221 = true := by
  decide +kernel

private theorem partL575k18h18_39 : entry false policyL575k18h18 18 18 96372 95628 5 1189455 41610 83221 = true := by
  decide +kernel

private theorem partL575k18h18_40 : entry false policyL575k18h18 18 18 95628 95202 5 1184043 41610 83221 = true := by
  decide +kernel

private theorem partL575k18h18_41 : entry false policyL575k18h18 18 18 95202 94946 5 1180933 41610 83221 = true := by
  decide +kernel

private theorem partL575k18h18_43 : entry false policyL575k18h18 18 18 94946 90903 4 520629699688 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_44 : entry false policyL575k18h18 18 18 90903 85522 4 536585685620 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_45 : entry false policyL575k18h18 18 18 85522 78399 4 558019665728 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_46 : entry false policyL575k18h18 18 18 78399 68966 4 586751637032 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_47 : entry false policyL575k18h18 18 18 68966 56442 4 625457593948 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_48 : entry false policyL575k18h18 18 18 56442 39628 4 678081524494 41610 62415 = true := by
  decide +kernel

private theorem partL575k18h18_49 : entry false policyL575k18h18 18 18 39628 16288 4 641792 41610 62415 = true := by
  decide +kernel

private theorem chainL575k18h18_50 : ChainAt false policyL575k18h18 18 18 16288 41610 62415 :=
  ChainAt.close (by decide +kernel : min 62415 (Maple.exteriorCost 16288) < 41610)

private theorem partL575k18h18_51 : entry false policyL575k18h18 18 18 94946 93325 4 443725589610 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_52 : entry false policyL575k18h18 18 18 93325 91174 4 450041583102 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_53 : entry false policyL575k18h18 18 18 91174 88372 4 458451574236 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_54 : entry false policyL575k18h18 18 18 88372 84667 4 469459562276 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_55 : entry false policyL575k18h18 18 18 84667 79762 4 484107545686 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_56 : entry false policyL575k18h18 18 18 79762 73294 4 503665522204 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_57 : entry false policyL575k18h18 18 18 73294 64756 4 529753488134 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_58 : entry false policyL575k18h18 18 18 64756 53447 4 564727436276 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_59 : entry false policyL575k18h18 18 18 53447 38184 4 612049349826 62415 83221 = true := by
  decide +kernel

private theorem partL575k18h18_60 : entry false policyL575k18h18 18 18 38184 13659 5 485002 62415 83221 = true := by
  decide +kernel

private theorem chainL575k18h18_61 : ChainAt false policyL575k18h18 18 18 13659 62415 83221 :=
  ChainAt.close (by decide +kernel : min 83221 (Maple.exteriorCost 13659) < 62415)

private theorem chainL575k18h18_59 : ChainAt false policyL575k18h18 18 18 53447 62415 83221 :=
  ChainAt.cons partL575k18h18_59 (ChainAt.cons partL575k18h18_60 (chainL575k18h18_61))

private theorem chainL575k18h18_42 : ChainAt false policyL575k18h18 18 18 94946 41610 83221 :=
  ChainAt.split (mid:=62415) (ChainAt.cons partL575k18h18_43 (ChainAt.cons partL575k18h18_44 (ChainAt.cons partL575k18h18_45 (ChainAt.cons partL575k18h18_46 (ChainAt.cons partL575k18h18_47 (ChainAt.cons partL575k18h18_48 (ChainAt.cons partL575k18h18_49 (chainL575k18h18_50)))))))) (ChainAt.cons partL575k18h18_51 (ChainAt.cons partL575k18h18_52 (ChainAt.cons partL575k18h18_53 (ChainAt.cons partL575k18h18_54 (ChainAt.cons partL575k18h18_55 (ChainAt.cons partL575k18h18_56 (ChainAt.cons partL575k18h18_57 (ChainAt.cons partL575k18h18_58 (chainL575k18h18_59)))))))))

private theorem chainL575k18h18_37 : ChainAt false policyL575k18h18 18 18 99529 41610 83221 :=
  ChainAt.cons partL575k18h18_37 (ChainAt.cons partL575k18h18_38 (ChainAt.cons partL575k18h18_39 (ChainAt.cons partL575k18h18_40 (ChainAt.cons partL575k18h18_41 (chainL575k18h18_42)))))

private theorem chainL575k18h18_26 : ChainAt false policyL575k18h18 18 18 99529 0 83221 :=
  ChainAt.split (mid:=41610) (chainL575k18h18_27) (chainL575k18h18_37)

private theorem partL575k18h18_62 : entry false policyL575k18h18 18 18 111580 108543 5 1241035 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_63 : entry false policyL575k18h18 18 18 108543 106463 5 1218107 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_64 : entry false policyL575k18h18 18 18 106463 105059 5 1202109 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_65 : entry false policyL575k18h18 18 18 105059 104241 5 1191169 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_66 : entry false policyL575k18h18 18 18 104241 103770 5 1184741 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_67 : entry false policyL575k18h18 18 18 103770 103466 5 1181021 83221 166442 = true := by
  decide +kernel

private theorem partL575k18h18_69 : entry false policyL575k18h18 18 18 103466 100668 5 1178611 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_70 : entry false policyL575k18h18 18 18 100668 98787 5 1156171 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_71 : entry false policyL575k18h18 18 18 98787 97611 5 1140793 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_72 : entry false policyL575k18h18 18 18 97611 96846 5 1131053 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_73 : entry false policyL575k18h18 18 18 96846 96288 5 1124663 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_74 : entry false policyL575k18h18 18 18 96288 95966 5 1119977 83221 124831 = true := by
  decide +kernel

private theorem partL575k18h18_76 : entry false policyL575k18h18 18 18 95966 94208 5 1117261 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_77 : entry false policyL575k18h18 18 18 94208 93038 5 1102297 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_78 : entry false policyL575k18h18 18 18 93038 92222 5 1092203 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_79 : entry false policyL575k18h18 18 18 92222 91705 5 1085097 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_80 : entry false policyL575k18h18 18 18 91705 91342 4 380021460586 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_81 : entry false policyL575k18h18 18 18 91342 90863 4 381427458796 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_82 : entry false policyL575k18h18 18 18 90863 90203 4 383287456424 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_83 : entry false policyL575k18h18 18 18 90203 89335 4 385849453120 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_84 : entry false policyL575k18h18 18 18 89335 88189 4 389225448724 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_85 : entry false policyL575k18h18 18 18 88189 86713 4 393689442822 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_86 : entry false policyL575k18h18 18 18 86713 84744 4 399455435052 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_87 : entry false policyL575k18h18 18 18 84744 82171 4 407171424376 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_88 : entry false policyL575k18h18 18 18 82171 78784 4 417299409852 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_89 : entry false policyL575k18h18 18 18 78784 74331 4 430707389632 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_90 : entry false policyL575k18h18 18 18 74331 68449 4 448473360874 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_91 : entry false policyL575k18h18 18 18 68449 60572 4 472185318242 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_92 : entry false policyL575k18h18 18 18 60572 49891 5 462109207462 83221 104026 = true := by
  decide +kernel

private theorem partL575k18h18_93 : entry false policyL575k18h18 18 18 49891 33477 5 570192 83221 104026 = true := by
  decide +kernel

private theorem chainL575k18h18_94 : ChainAt false policyL575k18h18 18 18 33477 83221 104026 :=
  ChainAt.close (by decide +kernel : min 104026 (Maple.exteriorCost 33477) < 83221)

private theorem chainL575k18h18_84 : ChainAt false policyL575k18h18 18 18 89335 83221 104026 :=
  ChainAt.cons partL575k18h18_84 (ChainAt.cons partL575k18h18_85 (ChainAt.cons partL575k18h18_86 (ChainAt.cons partL575k18h18_87 (ChainAt.cons partL575k18h18_88 (ChainAt.cons partL575k18h18_89 (ChainAt.cons partL575k18h18_90 (ChainAt.cons partL575k18h18_91 (ChainAt.cons partL575k18h18_92 (ChainAt.cons partL575k18h18_93 (chainL575k18h18_94))))))))))

private theorem partL575k18h18_95 : entry false policyL575k18h18 18 18 95966 94062 5 1075585 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_96 : entry false policyL575k18h18 18 18 94062 92772 5 1057773 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_97 : entry false policyL575k18h18 18 18 92772 91863 5 1045489 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_98 : entry false policyL575k18h18 18 18 91863 91247 5 1036721 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_99 : entry false policyL575k18h18 18 18 91247 90823 5 1030727 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_100 : entry false policyL575k18h18 18 18 90823 90516 5 1026577 104026 124831 = true := by
  decide +kernel

private theorem partL575k18h18_102 : entry false policyL575k18h18 18 18 90516 89302 4 308911332466 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_103 : entry false policyL575k18h18 18 18 89302 87670 4 313585325090 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_104 : entry false policyL575k18h18 18 18 87670 85531 4 319885314900 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_105 : entry false policyL575k18h18 18 18 85531 82636 4 328171301030 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_106 : entry false policyL575k18h18 18 18 82636 78748 4 339439281244 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_107 : entry false policyL575k18h18 18 18 78748 73528 4 354669252558 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_108 : entry false policyL575k18h18 18 18 73528 66357 5 334527168604 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_109 : entry false policyL575k18h18 18 18 66357 56041 5 362639096494 104026 114428 = true := by
  decide +kernel

private theorem partL575k18h18_110 : entry false policyL575k18h18 18 18 56041 39889 5 403778943570 104026 114428 = true := by
  decide +kernel

private theorem chainL575k18h18_111 : ChainAt false policyL575k18h18 18 18 39889 104026 114428 :=
  ChainAt.close (by decide +kernel : min 114428 (Maple.exteriorCost 39889) < 104026)

private theorem chainL575k18h18_103 : ChainAt false policyL575k18h18 18 18 89302 104026 114428 :=
  ChainAt.cons partL575k18h18_103 (ChainAt.cons partL575k18h18_104 (ChainAt.cons partL575k18h18_105 (ChainAt.cons partL575k18h18_106 (ChainAt.cons partL575k18h18_107 (ChainAt.cons partL575k18h18_108 (ChainAt.cons partL575k18h18_109 (ChainAt.cons partL575k18h18_110 (chainL575k18h18_111))))))))

private theorem partL575k18h18_112 : entry false policyL575k18h18 18 18 90516 89082 5 997357 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_113 : entry false policyL575k18h18 18 18 89082 88017 5 982211 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_114 : entry false policyL575k18h18 18 18 88017 86891 4 280885251644 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_115 : entry false policyL575k18h18 18 18 86891 85353 4 285219243676 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_116 : entry false policyL575k18h18 18 18 85353 83280 5 251471192780 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_117 : entry false policyL575k18h18 18 18 83280 80423 5 259345176862 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_118 : entry false policyL575k18h18 18 18 80423 76469 5 270247153550 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_119 : entry false policyL575k18h18 18 18 76469 70859 5 285427118172 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_120 : entry false policyL575k18h18 18 18 70859 62761 5 307159059808 114428 124831 = true := by
  decide +kernel

private theorem partL575k18h18_121 : entry false policyL575k18h18 18 18 62761 50321 5 338938946974 114428 124831 = true := by
  decide +kernel

private theorem chainL575k18h18_122 : ChainAt false policyL575k18h18 18 18 50321 114428 124831 :=
  ChainAt.close (by decide +kernel : min 124831 (Maple.exteriorCost 50321) < 114428)

private theorem chainL575k18h18_113 : ChainAt false policyL575k18h18 18 18 89082 114428 124831 :=
  ChainAt.cons partL575k18h18_113 (ChainAt.cons partL575k18h18_114 (ChainAt.cons partL575k18h18_115 (ChainAt.cons partL575k18h18_116 (ChainAt.cons partL575k18h18_117 (ChainAt.cons partL575k18h18_118 (ChainAt.cons partL575k18h18_119 (ChainAt.cons partL575k18h18_120 (ChainAt.cons partL575k18h18_121 (chainL575k18h18_122)))))))))

private theorem chainL575k18h18_101 : ChainAt false policyL575k18h18 18 18 90516 104026 124831 :=
  ChainAt.split (mid:=114428) (ChainAt.cons partL575k18h18_102 (chainL575k18h18_103)) (ChainAt.cons partL575k18h18_112 (chainL575k18h18_113))

private theorem chainL575k18h18_75 : ChainAt false policyL575k18h18 18 18 95966 83221 124831 :=
  ChainAt.split (mid:=104026) (ChainAt.cons partL575k18h18_76 (ChainAt.cons partL575k18h18_77 (ChainAt.cons partL575k18h18_78 (ChainAt.cons partL575k18h18_79 (ChainAt.cons partL575k18h18_80 (ChainAt.cons partL575k18h18_81 (ChainAt.cons partL575k18h18_82 (ChainAt.cons partL575k18h18_83 (chainL575k18h18_84))))))))) (ChainAt.cons partL575k18h18_95 (ChainAt.cons partL575k18h18_96 (ChainAt.cons partL575k18h18_97 (ChainAt.cons partL575k18h18_98 (ChainAt.cons partL575k18h18_99 (ChainAt.cons partL575k18h18_100 (chainL575k18h18_101)))))))

private theorem chainL575k18h18_70 : ChainAt false policyL575k18h18 18 18 100668 83221 124831 :=
  ChainAt.cons partL575k18h18_70 (ChainAt.cons partL575k18h18_71 (ChainAt.cons partL575k18h18_72 (ChainAt.cons partL575k18h18_73 (ChainAt.cons partL575k18h18_74 (chainL575k18h18_75)))))

private theorem partL575k18h18_123 : entry false policyL575k18h18 18 18 103466 100708 5 1101195 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_124 : entry false policyL575k18h18 18 18 100708 98624 5 1074765 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_125 : entry false policyL575k18h18 18 18 98624 97215 5 1054215 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_126 : entry false policyL575k18h18 18 18 97215 96150 5 1040017 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_127 : entry false policyL575k18h18 18 18 96150 95346 5 1029115 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_128 : entry false policyL575k18h18 18 18 95346 94794 5 1020781 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_129 : entry false policyL575k18h18 18 18 94794 94386 5 1015005 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_130 : entry false policyL575k18h18 18 18 94386 94120 5 1010709 124831 166442 = true := by
  decide +kernel

private theorem partL575k18h18_132 : entry false policyL575k18h18 18 18 94120 92362 5 1007895 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_133 : entry false policyL575k18h18 18 18 92362 91026 5 989023 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_134 : entry false policyL575k18h18 18 18 91026 90046 5 974353 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_135 : entry false policyL575k18h18 18 18 90046 89301 5 963399 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_136 : entry false policyL575k18h18 18 18 89301 88716 5 954957 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_137 : entry false policyL575k18h18 18 18 88716 88302 5 948257 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_138 : entry false policyL575k18h18 18 18 88302 87992 5 943475 124831 145636 = true := by
  decide +kernel

private theorem partL575k18h18_140 : entry false policyL575k18h18 18 18 87992 86836 5 939873 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_141 : entry false policyL575k18h18 18 18 86836 85845 5 208517134786 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_142 : entry false policyL575k18h18 18 18 85845 84419 5 212251126636 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_143 : entry false policyL575k18h18 18 18 84419 82457 5 217635114536 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_144 : entry false policyL575k18h18 18 18 82457 79660 5 225065097102 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_145 : entry false policyL575k18h18 18 18 79660 75686 5 235703070462 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_146 : entry false policyL575k18h18 18 18 75686 69910 5 250911028162 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_147 : entry false policyL575k18h18 18 18 69910 61176 5 273214953286 124831 135233 = true := by
  decide +kernel

private theorem partL575k18h18_148 : entry false policyL575k18h18 18 18 61176 44781 5 307408766734 124831 135233 = true := by
  decide +kernel

private theorem chainL575k18h18_149 : ChainAt false policyL575k18h18 18 18 44781 124831 135233 :=
  ChainAt.close (by decide +kernel : min 135233 (Maple.exteriorCost 44781) < 124831)

private theorem partL575k18h18_150 : entry false policyL575k18h18 18 18 87992 86207 5 905769 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_151 : entry false policyL575k18h18 18 18 86207 84778 5 882747 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_152 : entry false policyL575k18h18 18 18 84778 83268 5 179063042730 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_153 : entry false policyL575k18h18 18 18 83268 81087 5 184751027564 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_154 : entry false policyL575k18h18 18 18 81087 77906 5 192991004256 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_155 : entry false policyL575k18h18 18 18 77906 73068 5 205068966676 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_156 : entry false policyL575k18h18 18 18 73068 65684 5 223572898018 135233 145636 = true := by
  decide +kernel

private theorem partL575k18h18_157 : entry false policyL575k18h18 18 18 65684 51422 5 252134731614 135233 145636 = true := by
  decide +kernel

private theorem chainL575k18h18_158 : ChainAt false policyL575k18h18 18 18 51422 135233 145636 :=
  ChainAt.close (by decide +kernel : min 145636 (Maple.exteriorCost 51422) < 135233)

private theorem chainL575k18h18_139 : ChainAt false policyL575k18h18 18 18 87992 124831 145636 :=
  ChainAt.split (mid:=135233) (ChainAt.cons partL575k18h18_140 (ChainAt.cons partL575k18h18_141 (ChainAt.cons partL575k18h18_142 (ChainAt.cons partL575k18h18_143 (ChainAt.cons partL575k18h18_144 (ChainAt.cons partL575k18h18_145 (ChainAt.cons partL575k18h18_146 (ChainAt.cons partL575k18h18_147 (ChainAt.cons partL575k18h18_148 (chainL575k18h18_149)))))))))) (ChainAt.cons partL575k18h18_150 (ChainAt.cons partL575k18h18_151 (ChainAt.cons partL575k18h18_152 (ChainAt.cons partL575k18h18_153 (ChainAt.cons partL575k18h18_154 (ChainAt.cons partL575k18h18_155 (ChainAt.cons partL575k18h18_156 (ChainAt.cons partL575k18h18_157 (chainL575k18h18_158)))))))))

private theorem chainL575k18h18_138 : ChainAt false policyL575k18h18 18 18 88302 124831 145636 :=
  ChainAt.cons partL575k18h18_138 (chainL575k18h18_139)

private theorem partL575k18h18_159 : entry false policyL575k18h18 18 18 94120 91416 5 947219 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_160 : entry false policyL575k18h18 18 18 91416 89188 5 913175 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_161 : entry false policyL575k18h18 18 18 89188 87318 5 883647 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_162 : entry false policyL575k18h18 18 18 87318 85756 5 857669 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_163 : entry false policyL575k18h18 18 18 85756 84170 5 835013 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_164 : entry false policyL575k18h18 18 18 84170 82736 5 810993 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_165 : entry false policyL575k18h18 18 18 82736 81377 5 788269 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_166 : entry false policyL575k18h18 18 18 81377 80047 5 765723 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_167 : entry false policyL575k18h18 18 18 80047 78662 5 159790902350 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_168 : entry false policyL575k18h18 18 18 78662 76549 5 165026882116 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_169 : entry false policyL575k18h18 18 18 76549 72960 5 173040848002 145636 166442 = true := by
  decide +kernel

private theorem partL575k18h18_170 : entry false policyL575k18h18 18 18 72960 64980 5 186722776652 145636 166442 = true := by
  decide +kernel

private theorem chainL575k18h18_171 : ChainAt false policyL575k18h18 18 18 64980 145636 166442 :=
  ChainAt.close (by decide +kernel : min 166442 (Maple.exteriorCost 64980) < 145636)

private theorem chainL575k18h18_165 : ChainAt false policyL575k18h18 18 18 82736 145636 166442 :=
  ChainAt.cons partL575k18h18_165 (ChainAt.cons partL575k18h18_166 (ChainAt.cons partL575k18h18_167 (ChainAt.cons partL575k18h18_168 (ChainAt.cons partL575k18h18_169 (ChainAt.cons partL575k18h18_170 (chainL575k18h18_171))))))

private theorem chainL575k18h18_131 : ChainAt false policyL575k18h18 18 18 94120 124831 166442 :=
  ChainAt.split (mid:=145636) (ChainAt.cons partL575k18h18_132 (ChainAt.cons partL575k18h18_133 (ChainAt.cons partL575k18h18_134 (ChainAt.cons partL575k18h18_135 (ChainAt.cons partL575k18h18_136 (ChainAt.cons partL575k18h18_137 (chainL575k18h18_138))))))) (ChainAt.cons partL575k18h18_159 (ChainAt.cons partL575k18h18_160 (ChainAt.cons partL575k18h18_161 (ChainAt.cons partL575k18h18_162 (ChainAt.cons partL575k18h18_163 (ChainAt.cons partL575k18h18_164 (chainL575k18h18_165)))))))

private theorem chainL575k18h18_124 : ChainAt false policyL575k18h18 18 18 100708 124831 166442 :=
  ChainAt.cons partL575k18h18_124 (ChainAt.cons partL575k18h18_125 (ChainAt.cons partL575k18h18_126 (ChainAt.cons partL575k18h18_127 (ChainAt.cons partL575k18h18_128 (ChainAt.cons partL575k18h18_129 (ChainAt.cons partL575k18h18_130 (chainL575k18h18_131)))))))

private theorem chainL575k18h18_68 : ChainAt false policyL575k18h18 18 18 103466 83221 166442 :=
  ChainAt.split (mid:=124831) (ChainAt.cons partL575k18h18_69 (chainL575k18h18_70)) (ChainAt.cons partL575k18h18_123 (chainL575k18h18_124))

private theorem chainL575k18h18_18 : ChainAt false policyL575k18h18 18 18 111580 0 166442 :=
  ChainAt.split (mid:=83221) (ChainAt.cons partL575k18h18_19 (ChainAt.cons partL575k18h18_20 (ChainAt.cons partL575k18h18_21 (ChainAt.cons partL575k18h18_22 (ChainAt.cons partL575k18h18_23 (ChainAt.cons partL575k18h18_24 (ChainAt.cons partL575k18h18_25 (chainL575k18h18_26)))))))) (ChainAt.cons partL575k18h18_62 (ChainAt.cons partL575k18h18_63 (ChainAt.cons partL575k18h18_64 (ChainAt.cons partL575k18h18_65 (ChainAt.cons partL575k18h18_66 (ChainAt.cons partL575k18h18_67 (chainL575k18h18_68)))))))

private theorem chainL575k18h18_13 : ChainAt false policyL575k18h18 18 18 117859 0 166442 :=
  ChainAt.cons partL575k18h18_13 (ChainAt.cons partL575k18h18_14 (ChainAt.cons partL575k18h18_15 (ChainAt.cons partL575k18h18_16 (ChainAt.cons partL575k18h18_17 (chainL575k18h18_18)))))

private theorem partL575k18h18_172 : entry false policyL575k18h18 18 18 138739 129293 4 1335945 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_173 : entry false policyL575k18h18 18 18 129293 122973 4 1257245 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_174 : entry false policyL575k18h18 18 18 122973 118178 5 1200597 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_175 : entry false policyL575k18h18 18 18 118178 114002 5 1155007 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_176 : entry false policyL575k18h18 18 18 114002 110305 5 1113125 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_177 : entry false policyL575k18h18 18 18 110305 107048 5 1074065 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_178 : entry false policyL575k18h18 18 18 107048 103895 5 1037855 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_179 : entry false policyL575k18h18 18 18 103895 101054 5 1000923 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_180 : entry false policyL575k18h18 18 18 101054 98166 5 965793 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_181 : entry false policyL575k18h18 18 18 98166 95279 5 927947 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_182 : entry false policyL575k18h18 18 18 95279 92299 5 887521 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_183 : entry false policyL575k18h18 18 18 92299 88888 5 842419 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_184 : entry false policyL575k18h18 18 18 88888 85031 5 785265 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_185 : entry false policyL575k18h18 18 18 85031 79994 5 710257 166442 1000000 = true := by
  decide +kernel

private theorem partL575k18h18_186 : entry false policyL575k18h18 18 18 79994 72393 5 579665 166442 1000000 = true := by
  decide +kernel

private theorem chainL575k18h18_187 : ChainAt false policyL575k18h18 18 18 72393 166442 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 72393) < 166442)

private theorem chainL575k18h18_177 : ChainAt false policyL575k18h18 18 18 110305 166442 1000000 :=
  ChainAt.cons partL575k18h18_177 (ChainAt.cons partL575k18h18_178 (ChainAt.cons partL575k18h18_179 (ChainAt.cons partL575k18h18_180 (ChainAt.cons partL575k18h18_181 (ChainAt.cons partL575k18h18_182 (ChainAt.cons partL575k18h18_183 (ChainAt.cons partL575k18h18_184 (ChainAt.cons partL575k18h18_185 (ChainAt.cons partL575k18h18_186 (chainL575k18h18_187))))))))))

private theorem chainL575k18h18_7 : ChainAt false policyL575k18h18 18 18 138739 0 1000000 :=
  ChainAt.split (mid:=166442) (ChainAt.cons partL575k18h18_8 (ChainAt.cons partL575k18h18_9 (ChainAt.cons partL575k18h18_10 (ChainAt.cons partL575k18h18_11 (ChainAt.cons partL575k18h18_12 (chainL575k18h18_13)))))) (ChainAt.cons partL575k18h18_172 (ChainAt.cons partL575k18h18_173 (ChainAt.cons partL575k18h18_174 (ChainAt.cons partL575k18h18_175 (ChainAt.cons partL575k18h18_176 (chainL575k18h18_177))))))

private theorem coverL575k18h18 : Covers false policyL575k18h18 18 18 :=
  ChainAt.cons partL575k18h18_0 (ChainAt.cons partL575k18h18_1 (ChainAt.cons partL575k18h18_2 (ChainAt.cons partL575k18h18_3 (ChainAt.cons partL575k18h18_4 (ChainAt.cons partL575k18h18_5 (ChainAt.cons partL575k18h18_6 (chainL575k18h18_7)))))))

theorem rangeL575k18h18 : Section 575 578 18 18 :=
  section_of (p:=10368) (u:=103527) (P:=41973) coverL575k18h18 tollL575k18h18 gainL575k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
