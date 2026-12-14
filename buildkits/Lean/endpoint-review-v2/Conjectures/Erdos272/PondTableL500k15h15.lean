module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 518, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k15h15 : Mid.Policy := ⟨500, 518, 37, 15, 11080, 101398, false⟩

private theorem gainL500k15h15 : WorstPoint.Gram.checkGain true 14 33355 500 19 = true := by
  decide +kernel

private theorem tollL500k15h15 : WorstPoint.crestToll policyL500k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k15h15_1 : entry false policyL500k15h15 15 15 254000 234219 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k15h15_2 : entry false policyL500k15h15 15 15 234219 227015 3 1940849 0 500000 = true := by
  decide +kernel

private theorem partL500k15h15_3 : entry false policyL500k15h15 15 15 227015 223590 3 1910845 0 500000 = true := by
  decide +kernel

private theorem partL500k15h15_4 : entry false policyL500k15h15 15 15 223590 221427 3 1896415 0 500000 = true := by
  decide +kernel

private theorem partL500k15h15_6 : entry false policyL500k15h15 15 15 221427 206749 3 1887243 0 250000 = true := by
  decide +kernel

private theorem partL500k15h15_7 : entry false policyL500k15h15 15 15 206749 199437 3 1823789 0 250000 = true := by
  decide +kernel

private theorem partL500k15h15_8 : entry false policyL500k15h15 15 15 199437 196095 3 1791337 0 250000 = true := by
  decide +kernel

private theorem partL500k15h15_10 : entry false policyL500k15h15 15 15 196095 183738 3 1776307 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_11 : entry false policyL500k15h15 15 15 183738 174281 3 1719589 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_12 : entry false policyL500k15h15 15 15 174281 166717 4 1674881 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_13 : entry false policyL500k15h15 15 15 166717 160624 4 1638241 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_14 : entry false policyL500k15h15 15 15 160624 155646 4 1608119 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_15 : entry false policyL500k15h15 15 15 155646 151200 4 1583081 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_16 : entry false policyL500k15h15 15 15 151200 148042 4 1560379 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_17 : entry false policyL500k15h15 15 15 148042 145498 4 1544051 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_18 : entry false policyL500k15h15 15 15 145498 143283 4 1530771 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_19 : entry false policyL500k15h15 15 15 143283 140797 4 1519111 0 125000 = true := by
  decide +kernel

private theorem partL500k15h15_21 : entry false policyL500k15h15 15 15 140797 128796 4 1505919 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_22 : entry false policyL500k15h15 15 15 128796 119028 4 1440529 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_23 : entry false policyL500k15h15 15 15 119028 107172 4 1385019 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_24 : entry false policyL500k15h15 15 15 107172 96669 4 1314487 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_25 : entry false policyL500k15h15 15 15 96669 89082 4 1248667 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_26 : entry false policyL500k15h15 15 15 89082 83737 4 1198867 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_27 : entry false policyL500k15h15 15 15 83737 80280 4 1162495 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_28 : entry false policyL500k15h15 15 15 80280 77171 5 1138351 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_29 : entry false policyL500k15h15 15 15 77171 74258 5 1116189 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_30 : entry false policyL500k15h15 15 15 74258 72053 5 1095015 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_31 : entry false policyL500k15h15 15 15 72053 69975 5 1078709 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_32 : entry false policyL500k15h15 15 15 69975 68249 5 1063113 0 62500 = true := by
  decide +kernel

private theorem partL500k15h15_34 : entry false policyL500k15h15 15 15 68249 64587 5 1049983 0 31250 = true := by
  decide +kernel

private theorem partL500k15h15_35 : entry false policyL500k15h15 15 15 64587 61523 5 1021561 0 31250 = true := by
  decide +kernel

private theorem partL500k15h15_36 : entry false policyL500k15h15 15 15 61523 58959 5 997155 0 31250 = true := by
  decide +kernel

private theorem partL500k15h15_37 : entry false policyL500k15h15 15 15 58959 57170 5 976261 0 31250 = true := by
  decide +kernel

private theorem partL500k15h15_39 : entry false policyL500k15h15 15 15 57170 54538 5 961411 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_40 : entry false policyL500k15h15 15 15 54538 52400 5 939137 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_41 : entry false policyL500k15h15 15 15 52400 49343 4 843129763770 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_42 : entry false policyL500k15h15 15 15 49343 44157 4 856589750120 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_43 : entry false policyL500k15h15 15 15 44157 35375 4 879657725200 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_44 : entry false policyL500k15h15 15 15 35375 20357 4 919415676744 0 15625 = true := by
  decide +kernel

private theorem partL500k15h15_45 : entry false policyL500k15h15 15 15 20357 0 3 575712 0 15625 = true := by
  decide +kernel

private theorem chainL500k15h15_41 : ChainAt false policyL500k15h15 15 15 52400 0 15625 :=
  ChainAt.cons partL500k15h15_41 (ChainAt.cons partL500k15h15_42 (ChainAt.cons partL500k15h15_43 (ChainAt.cons partL500k15h15_44 (ChainAt.endAt partL500k15h15_45))))

private theorem partL500k15h15_46 : entry false policyL500k15h15 15 15 57170 54184 5 925463 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_47 : entry false policyL500k15h15 15 15 54184 51733 5 898181 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_48 : entry false policyL500k15h15 15 15 51733 49056 4 785567660688 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_49 : entry false policyL500k15h15 15 15 49056 44580 4 797247646438 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_50 : entry false policyL500k15h15 15 15 44580 36964 4 816945620826 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_51 : entry false policyL500k15h15 15 15 36964 23994 4 850963570880 15625 31250 = true := by
  decide +kernel

private theorem partL500k15h15_52 : entry false policyL500k15h15 15 15 23994 569 4 546036 15625 31250 = true := by
  decide +kernel

private theorem chainL500k15h15_53 : ChainAt false policyL500k15h15 15 15 569 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 569) < 15625)

private theorem chainL500k15h15_48 : ChainAt false policyL500k15h15 15 15 51733 15625 31250 :=
  ChainAt.cons partL500k15h15_48 (ChainAt.cons partL500k15h15_49 (ChainAt.cons partL500k15h15_50 (ChainAt.cons partL500k15h15_51 (ChainAt.cons partL500k15h15_52 (chainL500k15h15_53)))))

private theorem chainL500k15h15_38 : ChainAt false policyL500k15h15 15 15 57170 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL500k15h15_39 (ChainAt.cons partL500k15h15_40 (chainL500k15h15_41))) (ChainAt.cons partL500k15h15_46 (ChainAt.cons partL500k15h15_47 (chainL500k15h15_48)))

private theorem partL500k15h15_54 : entry false policyL500k15h15 15 15 68249 62011 5 987225 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_55 : entry false policyL500k15h15 15 15 62011 57125 5 931263 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_56 : entry false policyL500k15h15 15 15 57125 53443 5 884757 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_57 : entry false policyL500k15h15 15 15 53443 50415 5 847883 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_58 : entry false policyL500k15h15 15 15 50415 48209 5 816199 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_59 : entry false policyL500k15h15 15 15 48209 46467 5 792243 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_60 : entry false policyL500k15h15 15 15 46467 44740 4 748375521126 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_61 : entry false policyL500k15h15 15 15 44740 41718 4 755919508800 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_62 : entry false policyL500k15h15 15 15 41718 36668 4 716650 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_63 : entry false policyL500k15h15 15 15 36668 26269 4 651106 31250 62500 = true := by
  decide +kernel

private theorem partL500k15h15_64 : entry false policyL500k15h15 15 15 26269 3665 4 484886 31250 62500 = true := by
  decide +kernel

private theorem chainL500k15h15_65 : ChainAt false policyL500k15h15 15 15 3665 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 3665) < 31250)

private theorem chainL500k15h15_61 : ChainAt false policyL500k15h15 15 15 44740 31250 62500 :=
  ChainAt.cons partL500k15h15_61 (ChainAt.cons partL500k15h15_62 (ChainAt.cons partL500k15h15_63 (ChainAt.cons partL500k15h15_64 (chainL500k15h15_65))))

private theorem chainL500k15h15_33 : ChainAt false policyL500k15h15 15 15 68249 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k15h15_34 (ChainAt.cons partL500k15h15_35 (ChainAt.cons partL500k15h15_36 (ChainAt.cons partL500k15h15_37 (chainL500k15h15_38))))) (ChainAt.cons partL500k15h15_54 (ChainAt.cons partL500k15h15_55 (ChainAt.cons partL500k15h15_56 (ChainAt.cons partL500k15h15_57 (ChainAt.cons partL500k15h15_58 (ChainAt.cons partL500k15h15_59 (ChainAt.cons partL500k15h15_60 (chainL500k15h15_61))))))))

private theorem chainL500k15h15_27 : ChainAt false policyL500k15h15 15 15 83737 0 62500 :=
  ChainAt.cons partL500k15h15_27 (ChainAt.cons partL500k15h15_28 (ChainAt.cons partL500k15h15_29 (ChainAt.cons partL500k15h15_30 (ChainAt.cons partL500k15h15_31 (ChainAt.cons partL500k15h15_32 (chainL500k15h15_33))))))

private theorem partL500k15h15_66 : entry false policyL500k15h15 15 15 140797 125940 4 1459805 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_67 : entry false policyL500k15h15 15 15 125940 108892 4 1367203 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_68 : entry false policyL500k15h15 15 15 108892 95379 4 1251563 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_69 : entry false policyL500k15h15 15 15 95379 85333 4 1150633 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_70 : entry false policyL500k15h15 15 15 85333 78134 4 1068593 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_71 : entry false policyL500k15h15 15 15 78134 72988 5 1005085 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_72 : entry false policyL500k15h15 15 15 72988 68655 5 956703 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_73 : entry false policyL500k15h15 15 15 68655 64866 5 913651 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_74 : entry false policyL500k15h15 15 15 64866 61789 5 873965 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_75 : entry false policyL500k15h15 15 15 61789 59070 5 840107 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_76 : entry false policyL500k15h15 15 15 59070 56884 5 808783 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_77 : entry false policyL500k15h15 15 15 56884 54585 5 782511 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_78 : entry false policyL500k15h15 15 15 54585 52409 5 753689 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_79 : entry false policyL500k15h15 15 15 52409 49939 5 725123 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_80 : entry false policyL500k15h15 15 15 49939 46980 5 690937 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_81 : entry false policyL500k15h15 15 15 46980 44061 5 647017 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_82 : entry false policyL500k15h15 15 15 44061 38439 4 599682 62500 125000 = true := by
  decide +kernel

private theorem partL500k15h15_83 : entry false policyL500k15h15 15 15 38439 25646 4 491456 62500 125000 = true := by
  decide +kernel

private theorem chainL500k15h15_84 : ChainAt false policyL500k15h15 15 15 25646 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25646) < 62500)

private theorem chainL500k15h15_72 : ChainAt false policyL500k15h15 15 15 72988 62500 125000 :=
  ChainAt.cons partL500k15h15_72 (ChainAt.cons partL500k15h15_73 (ChainAt.cons partL500k15h15_74 (ChainAt.cons partL500k15h15_75 (ChainAt.cons partL500k15h15_76 (ChainAt.cons partL500k15h15_77 (ChainAt.cons partL500k15h15_78 (ChainAt.cons partL500k15h15_79 (ChainAt.cons partL500k15h15_80 (ChainAt.cons partL500k15h15_81 (ChainAt.cons partL500k15h15_82 (ChainAt.cons partL500k15h15_83 (chainL500k15h15_84))))))))))))

private theorem chainL500k15h15_20 : ChainAt false policyL500k15h15 15 15 140797 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k15h15_21 (ChainAt.cons partL500k15h15_22 (ChainAt.cons partL500k15h15_23 (ChainAt.cons partL500k15h15_24 (ChainAt.cons partL500k15h15_25 (ChainAt.cons partL500k15h15_26 (chainL500k15h15_27))))))) (ChainAt.cons partL500k15h15_66 (ChainAt.cons partL500k15h15_67 (ChainAt.cons partL500k15h15_68 (ChainAt.cons partL500k15h15_69 (ChainAt.cons partL500k15h15_70 (ChainAt.cons partL500k15h15_71 (chainL500k15h15_72)))))))

private theorem chainL500k15h15_13 : ChainAt false policyL500k15h15 15 15 166717 0 125000 :=
  ChainAt.cons partL500k15h15_13 (ChainAt.cons partL500k15h15_14 (ChainAt.cons partL500k15h15_15 (ChainAt.cons partL500k15h15_16 (ChainAt.cons partL500k15h15_17 (ChainAt.cons partL500k15h15_18 (ChainAt.cons partL500k15h15_19 (chainL500k15h15_20)))))))

private theorem partL500k15h15_85 : entry false policyL500k15h15 15 15 196095 178628 4 1738249 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_86 : entry false policyL500k15h15 15 15 178628 164414 4 1640841 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_87 : entry false policyL500k15h15 15 15 164414 153080 4 1556203 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_88 : entry false policyL500k15h15 15 15 153080 140361 4 1484547 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_89 : entry false policyL500k15h15 15 15 140361 125664 4 1398801 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_90 : entry false policyL500k15h15 15 15 125664 112664 4 1290919 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_91 : entry false policyL500k15h15 15 15 112664 102199 4 1185123 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_92 : entry false policyL500k15h15 15 15 102199 92612 4 1090277 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_93 : entry false policyL500k15h15 15 15 92612 83347 4 992763 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_94 : entry false policyL500k15h15 15 15 83347 74319 5 884329 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_95 : entry false policyL500k15h15 15 15 74319 62181 5 756603 125000 250000 = true := by
  decide +kernel

private theorem partL500k15h15_96 : entry false policyL500k15h15 15 15 62181 44841 5 494577 125000 250000 = true := by
  decide +kernel

private theorem chainL500k15h15_97 : ChainAt false policyL500k15h15 15 15 44841 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44841) < 125000)

private theorem chainL500k15h15_88 : ChainAt false policyL500k15h15 15 15 153080 125000 250000 :=
  ChainAt.cons partL500k15h15_88 (ChainAt.cons partL500k15h15_89 (ChainAt.cons partL500k15h15_90 (ChainAt.cons partL500k15h15_91 (ChainAt.cons partL500k15h15_92 (ChainAt.cons partL500k15h15_93 (ChainAt.cons partL500k15h15_94 (ChainAt.cons partL500k15h15_95 (ChainAt.cons partL500k15h15_96 (chainL500k15h15_97)))))))))

private theorem chainL500k15h15_9 : ChainAt false policyL500k15h15 15 15 196095 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k15h15_10 (ChainAt.cons partL500k15h15_11 (ChainAt.cons partL500k15h15_12 (chainL500k15h15_13)))) (ChainAt.cons partL500k15h15_85 (ChainAt.cons partL500k15h15_86 (ChainAt.cons partL500k15h15_87 (chainL500k15h15_88))))

private theorem partL500k15h15_98 : entry false policyL500k15h15 15 15 221427 195599 3 1843969 250000 500000 = true := by
  decide +kernel

private theorem partL500k15h15_99 : entry false policyL500k15h15 15 15 195599 183402 4 1679559 250000 500000 = true := by
  decide +kernel

private theorem partL500k15h15_100 : entry false policyL500k15h15 15 15 183402 171579 4 1593319 250000 500000 = true := by
  decide +kernel

private theorem partL500k15h15_101 : entry false policyL500k15h15 15 15 171579 152421 4 1502631 250000 500000 = true := by
  decide +kernel

private theorem partL500k15h15_102 : entry false policyL500k15h15 15 15 152421 129751 4 1334903 250000 500000 = true := by
  decide +kernel

private theorem partL500k15h15_103 : entry false policyL500k15h15 15 15 129751 103155 4 1075981 250000 500000 = true := by
  decide +kernel

private theorem chainL500k15h15_104 : ChainAt false policyL500k15h15 15 15 103155 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103155) < 250000)

private theorem chainL500k15h15_5 : ChainAt false policyL500k15h15 15 15 221427 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k15h15_6 (ChainAt.cons partL500k15h15_7 (ChainAt.cons partL500k15h15_8 (chainL500k15h15_9)))) (ChainAt.cons partL500k15h15_98 (ChainAt.cons partL500k15h15_99 (ChainAt.cons partL500k15h15_100 (ChainAt.cons partL500k15h15_101 (ChainAt.cons partL500k15h15_102 (ChainAt.cons partL500k15h15_103 (chainL500k15h15_104)))))))

private theorem partL500k15h15_105 : entry false policyL500k15h15 15 15 254000 212959 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k15h15_106 : entry false policyL500k15h15 15 15 212959 166195 4 1643237 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k15h15_107 : ChainAt false policyL500k15h15 15 15 166195 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166195) < 500000)

private theorem chainL500k15h15_0 : ChainAt false policyL500k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k15h15_1 (ChainAt.cons partL500k15h15_2 (ChainAt.cons partL500k15h15_3 (ChainAt.cons partL500k15h15_4 (chainL500k15h15_5))))) (ChainAt.cons partL500k15h15_105 (ChainAt.cons partL500k15h15_106 (chainL500k15h15_107)))

private theorem coverL500k15h15 : Covers false policyL500k15h15 15 15 :=
  chainL500k15h15_0

theorem rangeL500k15h15 : Section 500 518 15 15 :=
  section_of (N:=500) (M:=518) (k:=15) (H:=15) (p:=11080) (u:=101398) (P:=33355) coverL500k15h15 tollL500k15h15 gainL500k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
