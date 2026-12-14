module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 579 to 582, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL579k17h17 : Mid.Policy := ⟨579, 582, 29, 17, 10036, 102587, false⟩

private theorem gainextraL579k17h17 : WorstPoint.Gram.checkGain true 16 40065 579 4 = true := by
  decide +kernel

private theorem tollextraL579k17h17 : WorstPoint.crestToll policyextraL579k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL579k17h17_0 : entry false policyextraL579k17h17 17 17 254000 160883 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_1 : entry false policyextraL579k17h17 17 17 160883 142406 4 1608411 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_2 : entry false policyextraL579k17h17 17 17 142406 132689 4 1513471 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_3 : entry false policyextraL579k17h17 17 17 132689 127555 4 1461063 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_4 : entry false policyextraL579k17h17 17 17 127555 124613 4 1432595 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_5 : entry false policyextraL579k17h17 17 17 124613 117111 4 1416025 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_6 : entry false policyextraL579k17h17 17 17 117111 110243 4 1372861 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_7 : entry false policyextraL579k17h17 17 17 110243 105127 4 1332117 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_8 : entry false policyextraL579k17h17 17 17 105127 101602 4 1300933 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_9 : entry false policyextraL579k17h17 17 17 101602 99341 4 1279005 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_10 : entry false policyextraL579k17h17 17 17 99341 97785 4 1264739 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_11 : entry false policyextraL579k17h17 17 17 97785 96801 4 1254825 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_12 : entry false policyextraL579k17h17 17 17 96801 96136 4 1248517 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_13 : entry false policyextraL579k17h17 17 17 96136 95539 4 1244235 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_14 : entry false policyextraL579k17h17 17 17 95539 95186 4 1240377 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_15 : entry false policyextraL579k17h17 17 17 95186 94950 4 1238091 0 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_17 : entry false policyextraL579k17h17 17 17 94950 89182 4 1236561 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_18 : entry false policyextraL579k17h17 17 17 89182 86334 4 1198537 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_19 : entry false policyextraL579k17h17 17 17 86334 84968 4 1179307 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_20 : entry false policyextraL579k17h17 17 17 84968 84118 5 1169973 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_21 : entry false policyextraL579k17h17 17 17 84118 83519 5 1164127 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_22 : entry false policyextraL579k17h17 17 17 83519 83136 5 1159989 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_23 : entry false policyextraL579k17h17 17 17 83136 82903 5 1157335 0 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_25 : entry false policyextraL579k17h17 17 17 82903 79548 5 1155717 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_26 : entry false policyextraL579k17h17 17 17 79548 77351 5 1132173 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_27 : entry false policyextraL579k17h17 17 17 77351 75998 5 1116483 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_28 : entry false policyextraL579k17h17 17 17 75998 75084 5 1106711 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_29 : entry false policyextraL579k17h17 17 17 75084 74397 5 1100061 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_30 : entry false policyextraL579k17h17 17 17 74397 73950 5 1095035 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_31 : entry false policyextraL579k17h17 17 17 73950 73708 5 1091751 0 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_33 : entry false policyextraL579k17h17 17 17 73708 69630 4 769457859426 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_34 : entry false policyextraL579k17h17 17 17 69630 63671 4 786733846232 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_35 : entry false policyextraL579k17h17 17 17 63671 54796 4 812263825588 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_36 : entry false policyextraL579k17h17 17 17 54796 41643 4 850955791296 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_37 : entry false policyextraL579k17h17 17 17 41643 21984 4 909861730126 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_38 : entry false policyextraL579k17h17 17 17 21984 0 3 597082 0 26559 = true := by
  decide +kernel

private theorem partextraL579k17h17_39 : entry false policyextraL579k17h17 17 17 73708 71735 4 668183710024 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_40 : entry false policyextraL579k17h17 17 17 71735 68954 4 676389702068 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_41 : entry false policyextraL579k17h17 17 17 68954 64930 4 688015690444 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_42 : entry false policyextraL579k17h17 17 17 64930 59126 4 704963672702 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_43 : entry false policyextraL579k17h17 17 17 59126 50690 4 729681644916 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_44 : entry false policyextraL579k17h17 17 17 50690 38250 4 766203598814 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_45 : entry false policyextraL579k17h17 17 17 38250 18839 4 691430 26559 53118 = true := by
  decide +kernel

private theorem partextraL579k17h17_46 : entry false policyextraL579k17h17 17 17 18839 0 2 360060 26559 53118 = true := by
  decide +kernel

private theorem chainextraL579k17h17_32 : ChainAt false policyextraL579k17h17 17 17 73708 0 53118 :=
  ChainAt.split (mid:=26559) (ChainAt.cons partextraL579k17h17_33 (ChainAt.cons partextraL579k17h17_34 (ChainAt.cons partextraL579k17h17_35 (ChainAt.cons partextraL579k17h17_36 (ChainAt.cons partextraL579k17h17_37 (ChainAt.endAt partextraL579k17h17_38)))))) (ChainAt.cons partextraL579k17h17_39 (ChainAt.cons partextraL579k17h17_40 (ChainAt.cons partextraL579k17h17_41 (ChainAt.cons partextraL579k17h17_42 (ChainAt.cons partextraL579k17h17_43 (ChainAt.cons partextraL579k17h17_44 (ChainAt.cons partextraL579k17h17_45 (ChainAt.endAt partextraL579k17h17_46))))))))

private theorem chainextraL579k17h17_27 : ChainAt false policyextraL579k17h17 17 17 77351 0 53118 :=
  ChainAt.cons partextraL579k17h17_27 (ChainAt.cons partextraL579k17h17_28 (ChainAt.cons partextraL579k17h17_29 (ChainAt.cons partextraL579k17h17_30 (ChainAt.cons partextraL579k17h17_31 (chainextraL579k17h17_32)))))

private theorem partextraL579k17h17_47 : entry false policyextraL579k17h17 17 17 82903 80252 5 1065639 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_48 : entry false policyextraL579k17h17 17 17 80252 78488 5 1043177 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_49 : entry false policyextraL579k17h17 17 17 78488 77228 5 1027925 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_50 : entry false policyextraL579k17h17 17 17 77228 76389 5 1016875 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_51 : entry false policyextraL579k17h17 17 17 76389 75851 5 1009441 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_52 : entry false policyextraL579k17h17 17 17 75851 75517 5 1004641 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_53 : entry false policyextraL579k17h17 17 17 75517 75067 5 1001649 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_54 : entry false policyextraL579k17h17 17 17 75067 74805 5 997601 53118 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_56 : entry false policyextraL579k17h17 17 17 74805 72946 5 995237 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_57 : entry false policyextraL579k17h17 17 17 72946 71689 5 978269 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_58 : entry false policyextraL579k17h17 17 17 71689 70840 5 966605 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_59 : entry false policyextraL579k17h17 17 17 70840 69926 4 579943538578 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_60 : entry false policyextraL579k17h17 17 17 69926 68618 4 583705533678 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_61 : entry false policyextraL579k17h17 17 17 68618 66721 4 589103526522 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_62 : entry false policyextraL579k17h17 17 17 66721 63974 4 596957515820 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_63 : entry false policyextraL579k17h17 17 17 63974 60031 4 608389499602 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_64 : entry false policyextraL579k17h17 17 17 60031 54317 4 624919474640 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_65 : entry false policyextraL579k17h17 17 17 54317 45938 4 649131434210 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_66 : entry false policyextraL579k17h17 17 17 45938 32689 4 677114 53118 79677 = true := by
  decide +kernel

private theorem partextraL579k17h17_67 : entry false policyextraL579k17h17 17 17 32689 6746 4 440942 53118 79677 = true := by
  decide +kernel

private theorem chainextraL579k17h17_68 : ChainAt false policyextraL579k17h17 17 17 6746 53118 79677 :=
  ChainAt.close (by decide +kernel : min 79677 (Maple.exteriorCost 6746) < 53118)

private theorem chainextraL579k17h17_63 : ChainAt false policyextraL579k17h17 17 17 63974 53118 79677 :=
  ChainAt.cons partextraL579k17h17_63 (ChainAt.cons partextraL579k17h17_64 (ChainAt.cons partextraL579k17h17_65 (ChainAt.cons partextraL579k17h17_66 (ChainAt.cons partextraL579k17h17_67 (chainextraL579k17h17_68)))))

private theorem partextraL579k17h17_69 : entry false policyextraL579k17h17 17 17 74805 72575 5 928115 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_70 : entry false policyextraL579k17h17 17 17 72575 70982 5 904421 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_71 : entry false policyextraL579k17h17 17 17 70982 69769 5 887021 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_72 : entry false policyextraL579k17h17 17 17 69769 68863 5 873483 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_73 : entry false policyextraL579k17h17 17 17 68863 68166 5 863203 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_74 : entry false policyextraL579k17h17 17 17 68166 67659 5 855189 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_75 : entry false policyextraL579k17h17 17 17 67659 67206 4 493933343232 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_76 : entry false policyextraL579k17h17 17 17 67206 66519 4 495783339780 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_77 : entry false policyextraL579k17h17 17 17 66519 65516 4 498591334464 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_78 : entry false policyextraL579k17h17 17 17 65516 64114 4 502699326532 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_79 : entry false policyextraL579k17h17 17 17 64114 62103 4 508455315084 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_80 : entry false policyextraL579k17h17 17 17 62103 59038 4 516741297854 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_81 : entry false policyextraL579k17h17 17 17 59038 54612 4 529439269496 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_82 : entry false policyextraL579k17h17 17 17 54612 47288 4 674990 79677 106236 = true := by
  decide +kernel

private theorem partextraL579k17h17_83 : entry false policyextraL579k17h17 17 17 47288 33402 4 543600 79677 106236 = true := by
  decide +kernel

private theorem chainextraL579k17h17_84 : ChainAt false policyextraL579k17h17 17 17 33402 79677 106236 :=
  ChainAt.close (by decide +kernel : min 106236 (Maple.exteriorCost 33402) < 79677)

private theorem chainextraL579k17h17_76 : ChainAt false policyextraL579k17h17 17 17 67206 79677 106236 :=
  ChainAt.cons partextraL579k17h17_76 (ChainAt.cons partextraL579k17h17_77 (ChainAt.cons partextraL579k17h17_78 (ChainAt.cons partextraL579k17h17_79 (ChainAt.cons partextraL579k17h17_80 (ChainAt.cons partextraL579k17h17_81 (ChainAt.cons partextraL579k17h17_82 (ChainAt.cons partextraL579k17h17_83 (chainextraL579k17h17_84))))))))

private theorem chainextraL579k17h17_55 : ChainAt false policyextraL579k17h17 17 17 74805 53118 106236 :=
  ChainAt.split (mid:=79677) (ChainAt.cons partextraL579k17h17_56 (ChainAt.cons partextraL579k17h17_57 (ChainAt.cons partextraL579k17h17_58 (ChainAt.cons partextraL579k17h17_59 (ChainAt.cons partextraL579k17h17_60 (ChainAt.cons partextraL579k17h17_61 (ChainAt.cons partextraL579k17h17_62 (chainextraL579k17h17_63)))))))) (ChainAt.cons partextraL579k17h17_69 (ChainAt.cons partextraL579k17h17_70 (ChainAt.cons partextraL579k17h17_71 (ChainAt.cons partextraL579k17h17_72 (ChainAt.cons partextraL579k17h17_73 (ChainAt.cons partextraL579k17h17_74 (ChainAt.cons partextraL579k17h17_75 (chainextraL579k17h17_76))))))))

private theorem chainextraL579k17h17_49 : ChainAt false policyextraL579k17h17 17 17 78488 53118 106236 :=
  ChainAt.cons partextraL579k17h17_49 (ChainAt.cons partextraL579k17h17_50 (ChainAt.cons partextraL579k17h17_51 (ChainAt.cons partextraL579k17h17_52 (ChainAt.cons partextraL579k17h17_53 (ChainAt.cons partextraL579k17h17_54 (chainextraL579k17h17_55))))))

private theorem chainextraL579k17h17_24 : ChainAt false policyextraL579k17h17 17 17 82903 0 106236 :=
  ChainAt.split (mid:=53118) (ChainAt.cons partextraL579k17h17_25 (ChainAt.cons partextraL579k17h17_26 (chainextraL579k17h17_27))) (ChainAt.cons partextraL579k17h17_47 (ChainAt.cons partextraL579k17h17_48 (chainextraL579k17h17_49)))

private theorem partextraL579k17h17_85 : entry false policyextraL579k17h17 17 17 94950 91124 4 1061729 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_86 : entry false policyextraL579k17h17 17 17 91124 88384 5 1024707 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_87 : entry false policyextraL579k17h17 17 17 88384 85970 5 997115 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_88 : entry false policyextraL579k17h17 17 17 85970 83614 5 971971 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_89 : entry false policyextraL579k17h17 17 17 83614 81465 5 946597 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_90 : entry false policyextraL579k17h17 17 17 81465 79575 5 922659 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_91 : entry false policyextraL579k17h17 17 17 79575 77774 5 900913 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_92 : entry false policyextraL579k17h17 17 17 77774 76131 5 879527 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_93 : entry false policyextraL579k17h17 17 17 76131 74661 5 859399 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_94 : entry false policyextraL579k17h17 17 17 74661 73118 5 840839 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_95 : entry false policyextraL579k17h17 17 17 73118 71674 5 820745 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_96 : entry false policyextraL579k17h17 17 17 71674 70341 5 801317 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_97 : entry false policyextraL579k17h17 17 17 70341 68956 5 782789 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_98 : entry false policyextraL579k17h17 17 17 68956 67523 5 762873 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_99 : entry false policyextraL579k17h17 17 17 67523 66107 5 741473 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_100 : entry false policyextraL579k17h17 17 17 66107 64567 5 719433 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_101 : entry false policyextraL579k17h17 17 17 64567 63028 5 694311 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_102 : entry false policyextraL579k17h17 17 17 63028 60897 4 667810 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_103 : entry false policyextraL579k17h17 17 17 60897 56771 4 628308 106236 1000000 = true := by
  decide +kernel

private theorem partextraL579k17h17_104 : entry false policyextraL579k17h17 17 17 56771 48032 4 440310978640 106236 1000000 = true := by
  decide +kernel

private theorem chainextraL579k17h17_105 : ChainAt false policyextraL579k17h17 17 17 48032 106236 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48032) < 106236)

private theorem chainextraL579k17h17_95 : ChainAt false policyextraL579k17h17 17 17 73118 106236 1000000 :=
  ChainAt.cons partextraL579k17h17_95 (ChainAt.cons partextraL579k17h17_96 (ChainAt.cons partextraL579k17h17_97 (ChainAt.cons partextraL579k17h17_98 (ChainAt.cons partextraL579k17h17_99 (ChainAt.cons partextraL579k17h17_100 (ChainAt.cons partextraL579k17h17_101 (ChainAt.cons partextraL579k17h17_102 (ChainAt.cons partextraL579k17h17_103 (ChainAt.cons partextraL579k17h17_104 (chainextraL579k17h17_105))))))))))

private theorem chainextraL579k17h17_16 : ChainAt false policyextraL579k17h17 17 17 94950 0 1000000 :=
  ChainAt.split (mid:=106236) (ChainAt.cons partextraL579k17h17_17 (ChainAt.cons partextraL579k17h17_18 (ChainAt.cons partextraL579k17h17_19 (ChainAt.cons partextraL579k17h17_20 (ChainAt.cons partextraL579k17h17_21 (ChainAt.cons partextraL579k17h17_22 (ChainAt.cons partextraL579k17h17_23 (chainextraL579k17h17_24)))))))) (ChainAt.cons partextraL579k17h17_85 (ChainAt.cons partextraL579k17h17_86 (ChainAt.cons partextraL579k17h17_87 (ChainAt.cons partextraL579k17h17_88 (ChainAt.cons partextraL579k17h17_89 (ChainAt.cons partextraL579k17h17_90 (ChainAt.cons partextraL579k17h17_91 (ChainAt.cons partextraL579k17h17_92 (ChainAt.cons partextraL579k17h17_93 (ChainAt.cons partextraL579k17h17_94 (chainextraL579k17h17_95)))))))))))

private theorem chainextraL579k17h17_13 : ChainAt false policyextraL579k17h17 17 17 96136 0 1000000 :=
  ChainAt.cons partextraL579k17h17_13 (ChainAt.cons partextraL579k17h17_14 (ChainAt.cons partextraL579k17h17_15 (chainextraL579k17h17_16)))

private theorem coverextraL579k17h17 : Covers false policyextraL579k17h17 17 17 :=
  ChainAt.cons partextraL579k17h17_0 (ChainAt.cons partextraL579k17h17_1 (ChainAt.cons partextraL579k17h17_2 (ChainAt.cons partextraL579k17h17_3 (ChainAt.cons partextraL579k17h17_4 (ChainAt.cons partextraL579k17h17_5 (ChainAt.cons partextraL579k17h17_6 (ChainAt.cons partextraL579k17h17_7 (ChainAt.cons partextraL579k17h17_8 (ChainAt.cons partextraL579k17h17_9 (ChainAt.cons partextraL579k17h17_10 (ChainAt.cons partextraL579k17h17_11 (ChainAt.cons partextraL579k17h17_12 (chainextraL579k17h17_13)))))))))))))

theorem rangeextraL579k17h17 : Section 579 582 17 17 :=
  section_of (k:=17) (H:=17) (N:=579) (M:=582) (p:=10036) (u:=102587) (P:=40065) coverextraL579k17h17 tollextraL579k17h17 gainextraL579k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
