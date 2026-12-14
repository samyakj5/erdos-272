module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 579 to 582, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL579k16h16 : Mid.Policy := ⟨579, 582, 8, 5, 9576, 101373, false⟩

private theorem gainL579k16h16 : WorstPoint.Gram.checkGain true 15 37240 579 4 = true := by
  decide +kernel

private theorem tollL579k16h16 : WorstPoint.crestToll policyL579k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL579k16h16_0 : entry false policyL579k16h16 16 16 254000 156086 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_1 : entry false policyL579k16h16 16 16 156086 135907 4 1583821 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_2 : entry false policyL579k16h16 16 16 135907 124104 4 1478135 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_3 : entry false policyL579k16h16 16 16 124104 112751 4 1412647 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_4 : entry false policyL579k16h16 16 16 112751 102703 4 1346649 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_5 : entry false policyL579k16h16 16 16 102703 95592 4 1285405 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_6 : entry false policyL579k16h16 16 16 95592 90560 4 1240231 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_7 : entry false policyL579k16h16 16 16 90560 86859 4 1207239 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_8 : entry false policyL579k16h16 16 16 86859 84428 4 1182387 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_9 : entry false policyL579k16h16 16 16 84428 82757 4 1165771 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_10 : entry false policyL579k16h16 16 16 82757 81353 4 1154213 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_11 : entry false policyL579k16h16 16 16 81353 80371 4 1144409 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_12 : entry false policyL579k16h16 16 16 80371 79772 4 1137503 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_13 : entry false policyL579k16h16 16 16 79772 79263 4 1133269 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_14 : entry false policyL579k16h16 16 16 79263 78930 4 1129659 0 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_16 : entry false policyL579k16h16 16 16 78930 73757 4 1127291 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_17 : entry false policyL579k16h16 16 16 73757 70732 4 1089841 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_18 : entry false policyL579k16h16 16 16 70732 68974 4 1067331 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_19 : entry false policyL579k16h16 16 16 68974 68006 4 1054029 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_20 : entry false policyL579k16h16 16 16 68006 67433 4 1046631 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_21 : entry false policyL579k16h16 16 16 67433 67149 4 1042227 0 86394 = true := by
  decide +kernel

private theorem partL579k16h16_23 : entry false policyL579k16h16 16 16 67149 64405 4 1040037 0 43197 = true := by
  decide +kernel

private theorem partL579k16h16_24 : entry false policyL579k16h16 16 16 64405 62887 4 1018637 0 43197 = true := by
  decide +kernel

private theorem partL579k16h16_25 : entry false policyL579k16h16 16 16 62887 62044 4 1006603 0 43197 = true := by
  decide +kernel

private theorem partL579k16h16_26 : entry false policyL579k16h16 16 16 62044 61564 4 999857 0 43197 = true := by
  decide +kernel

private theorem partL579k16h16_27 : entry false policyL579k16h16 16 16 61564 61283 4 995995 0 43197 = true := by
  decide +kernel

private theorem partL579k16h16_29 : entry false policyL579k16h16 16 16 61283 59700 4 993729 0 21598 = true := by
  decide +kernel

private theorem partL579k16h16_30 : entry false policyL579k16h16 16 16 59700 58744 4 980855 0 21598 = true := by
  decide +kernel

private theorem partL579k16h16_31 : entry false policyL579k16h16 16 16 58744 58224 4 972999 0 21598 = true := by
  decide +kernel

private theorem partL579k16h16_32 : entry false policyL579k16h16 16 16 58224 57947 4 968697 0 21598 = true := by
  decide +kernel

private theorem partL579k16h16_34 : entry false policyL579k16h16 16 16 57947 56890 4 845187811584 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_35 : entry false policyL579k16h16 16 16 56890 55059 4 849835807410 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_36 : entry false policyL579k16h16 16 16 55059 51964 4 857917800014 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_37 : entry false policyL579k16h16 16 16 51964 46726 4 871657786992 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_38 : entry false policyL579k16h16 16 16 46726 37717 4 895155763312 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_39 : entry false policyL579k16h16 16 16 37717 21986 4 936317716662 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_40 : entry false policyL579k16h16 16 16 21986 0 3 1057569654186 0 10799 = true := by
  decide +kernel

private theorem partL579k16h16_41 : entry false policyL579k16h16 16 16 57947 57163 4 803335745626 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_42 : entry false policyL579k16h16 16 16 57163 55804 4 806757742184 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_43 : entry false policyL579k16h16 16 16 55804 53491 4 812703736108 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_44 : entry false policyL579k16h16 16 16 53491 49630 4 822871725436 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_45 : entry false policyL579k16h16 16 16 49630 43044 4 839969706596 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_46 : entry false policyL579k16h16 16 16 43044 31746 4 869517671014 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_47 : entry false policyL579k16h16 16 16 31746 11576 4 921389596120 10799 21598 = true := by
  decide +kernel

private theorem partL579k16h16_48 : entry false policyL579k16h16 16 16 11576 0 2 340212 10799 21598 = true := by
  decide +kernel

private theorem chainL579k16h16_33 : ChainAt false policyL579k16h16 16 16 57947 0 21598 :=
  ChainAt.split (mid:=10799) (ChainAt.cons partL579k16h16_34 (ChainAt.cons partL579k16h16_35 (ChainAt.cons partL579k16h16_36 (ChainAt.cons partL579k16h16_37 (ChainAt.cons partL579k16h16_38 (ChainAt.cons partL579k16h16_39 (ChainAt.endAt partL579k16h16_40))))))) (ChainAt.cons partL579k16h16_41 (ChainAt.cons partL579k16h16_42 (ChainAt.cons partL579k16h16_43 (ChainAt.cons partL579k16h16_44 (ChainAt.cons partL579k16h16_45 (ChainAt.cons partL579k16h16_46 (ChainAt.cons partL579k16h16_47 (ChainAt.endAt partL579k16h16_48))))))))

private theorem partL579k16h16_49 : entry false policyL579k16h16 16 16 61283 59973 4 946491 21598 43197 = true := by
  decide +kernel

private theorem partL579k16h16_50 : entry false policyL579k16h16 16 16 59973 59187 4 934767 21598 43197 = true := by
  decide +kernel

private theorem partL579k16h16_51 : entry false policyL579k16h16 16 16 59187 58727 4 927659 21598 43197 = true := by
  decide +kernel

private theorem partL579k16h16_52 : entry false policyL579k16h16 16 16 58727 58474 4 923471 21598 43197 = true := by
  decide +kernel

private theorem partL579k16h16_54 : entry false policyL579k16h16 16 16 58474 57536 4 921159 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_55 : entry false policyL579k16h16 16 16 57536 56805 4 763493676026 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_56 : entry false policyL579k16h16 16 16 56805 55593 4 766665672418 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_57 : entry false policyL579k16h16 16 16 55593 53504 4 771935666326 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_58 : entry false policyL579k16h16 16 16 53504 49996 4 781055655496 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_59 : entry false policyL579k16h16 16 16 49996 43986 4 796471636284 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_60 : entry false policyL579k16h16 16 16 43986 33650 4 823195599872 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_61 : entry false policyL579k16h16 16 16 33650 15248 4 870111523020 21598 32397 = true := by
  decide +kernel

private theorem partL579k16h16_62 : entry false policyL579k16h16 16 16 15248 0 2 316984 21598 32397 = true := by
  decide +kernel

private theorem chainL579k16h16_61 : ChainAt false policyL579k16h16 16 16 33650 21598 32397 :=
  ChainAt.cons partL579k16h16_61 (ChainAt.endAt partL579k16h16_62)

private theorem partL579k16h16_63 : entry false policyL579k16h16 16 16 58474 57469 4 893295 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_64 : entry false policyL579k16h16 16 16 57469 56843 4 883491 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_65 : entry false policyL579k16h16 16 16 56843 55976 4 725073602396 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_66 : entry false policyL579k16h16 16 16 55976 54469 4 728815597518 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_67 : entry false policyL579k16h16 16 16 54469 51933 4 735339588834 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_68 : entry false policyL579k16h16 16 16 51933 47631 4 746367573584 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_69 : entry false policyL579k16h16 16 16 47631 40218 4 765231545658 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_70 : entry false policyL579k16h16 16 16 40218 27222 4 798205489814 32397 43197 = true := by
  decide +kernel

private theorem partL579k16h16_71 : entry false policyL579k16h16 16 16 27222 3287 4 857533350778 32397 43197 = true := by
  decide +kernel

private theorem chainL579k16h16_72 : ChainAt false policyL579k16h16 16 16 3287 32397 43197 :=
  ChainAt.close (by decide +kernel : min 43197 (Maple.exteriorCost 3287) < 32397)

private theorem chainL579k16h16_70 : ChainAt false policyL579k16h16 16 16 40218 32397 43197 :=
  ChainAt.cons partL579k16h16_70 (ChainAt.cons partL579k16h16_71 (chainL579k16h16_72))

private theorem chainL579k16h16_53 : ChainAt false policyL579k16h16 16 16 58474 21598 43197 :=
  ChainAt.split (mid:=32397) (ChainAt.cons partL579k16h16_54 (ChainAt.cons partL579k16h16_55 (ChainAt.cons partL579k16h16_56 (ChainAt.cons partL579k16h16_57 (ChainAt.cons partL579k16h16_58 (ChainAt.cons partL579k16h16_59 (ChainAt.cons partL579k16h16_60 (chainL579k16h16_61)))))))) (ChainAt.cons partL579k16h16_63 (ChainAt.cons partL579k16h16_64 (ChainAt.cons partL579k16h16_65 (ChainAt.cons partL579k16h16_66 (ChainAt.cons partL579k16h16_67 (ChainAt.cons partL579k16h16_68 (ChainAt.cons partL579k16h16_69 (chainL579k16h16_70))))))))

private theorem chainL579k16h16_28 : ChainAt false policyL579k16h16 16 16 61283 0 43197 :=
  ChainAt.split (mid:=21598) (ChainAt.cons partL579k16h16_29 (ChainAt.cons partL579k16h16_30 (ChainAt.cons partL579k16h16_31 (ChainAt.cons partL579k16h16_32 (chainL579k16h16_33))))) (ChainAt.cons partL579k16h16_49 (ChainAt.cons partL579k16h16_50 (ChainAt.cons partL579k16h16_51 (ChainAt.cons partL579k16h16_52 (chainL579k16h16_53)))))

private theorem chainL579k16h16_27 : ChainAt false policyL579k16h16 16 16 61564 0 43197 :=
  ChainAt.cons partL579k16h16_27 (chainL579k16h16_28)

private theorem partL579k16h16_73 : entry false policyL579k16h16 16 16 67149 64853 4 947969 43197 86394 = true := by
  decide +kernel

private theorem partL579k16h16_74 : entry false policyL579k16h16 16 16 64853 63483 4 926289 43197 86394 = true := by
  decide +kernel

private theorem partL579k16h16_75 : entry false policyL579k16h16 16 16 63483 62598 4 913081 43197 86394 = true := by
  decide +kernel

private theorem partL579k16h16_76 : entry false policyL579k16h16 16 16 62598 62085 4 904435 43197 86394 = true := by
  decide +kernel

private theorem partL579k16h16_77 : entry false policyL579k16h16 16 16 62085 61787 4 899379 43197 86394 = true := by
  decide +kernel

private theorem partL579k16h16_79 : entry false policyL579k16h16 16 16 61787 60208 4 896429 43197 64795 = true := by
  decide +kernel

private theorem partL579k16h16_80 : entry false policyL579k16h16 16 16 60208 59241 4 880611 43197 64795 = true := by
  decide +kernel

private theorem partL579k16h16_81 : entry false policyL579k16h16 16 16 59241 58647 4 870767 43197 64795 = true := by
  decide +kernel

private theorem partL579k16h16_82 : entry false policyL579k16h16 16 16 58647 58303 4 864657 43197 64795 = true := by
  decide +kernel

private theorem partL579k16h16_84 : entry false policyL579k16h16 16 16 58303 57255 4 861097 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_85 : entry false policyL579k16h16 16 16 57255 56597 4 850149 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_86 : entry false policyL579k16h16 16 16 56597 55820 4 684921528112 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_87 : entry false policyL579k16h16 16 16 55820 54463 4 688253523146 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_88 : entry false policyL579k16h16 16 16 54463 52155 4 694089514264 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_89 : entry false policyL579k16h16 16 16 52155 48226 4 704057498494 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_90 : entry false policyL579k16h16 16 16 48226 41427 4 721149469464 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_91 : entry false policyL579k16h16 16 16 41427 29461 4 751111410858 43197 53996 = true := by
  decide +kernel

private theorem partL579k16h16_92 : entry false policyL579k16h16 16 16 29461 7105 4 454958 43197 53996 = true := by
  decide +kernel

private theorem chainL579k16h16_93 : ChainAt false policyL579k16h16 16 16 7105 43197 53996 :=
  ChainAt.close (by decide +kernel : min 53996 (Maple.exteriorCost 7105) < 43197)

private theorem chainL579k16h16_91 : ChainAt false policyL579k16h16 16 16 41427 43197 53996 :=
  ChainAt.cons partL579k16h16_91 (ChainAt.cons partL579k16h16_92 (chainL579k16h16_93))

private theorem partL579k16h16_94 : entry false policyL579k16h16 16 16 58303 56994 4 827425 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_95 : entry false policyL579k16h16 16 16 56994 56175 4 812645 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_96 : entry false policyL579k16h16 16 16 56175 55269 4 645729448964 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_97 : entry false policyL579k16h16 16 16 55269 53702 4 649595442272 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_98 : entry false policyL579k16h16 16 16 53702 51032 4 656299430316 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_99 : entry false policyL579k16h16 16 16 51032 46376 4 667779408730 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_100 : entry false policyL579k16h16 16 16 46376 38217 4 687969366666 53996 64795 = true := by
  decide +kernel

private theorem partL579k16h16_101 : entry false policyL579k16h16 16 16 38217 23377 4 723897272624 53996 64795 = true := by
  decide +kernel

private theorem chainL579k16h16_102 : ChainAt false policyL579k16h16 16 16 23377 53996 64795 :=
  ChainAt.close (by decide +kernel : min 64795 (Maple.exteriorCost 23377) < 53996)

private theorem chainL579k16h16_101 : ChainAt false policyL579k16h16 16 16 38217 53996 64795 :=
  ChainAt.cons partL579k16h16_101 (chainL579k16h16_102)

private theorem chainL579k16h16_83 : ChainAt false policyL579k16h16 16 16 58303 43197 64795 :=
  ChainAt.split (mid:=53996) (ChainAt.cons partL579k16h16_84 (ChainAt.cons partL579k16h16_85 (ChainAt.cons partL579k16h16_86 (ChainAt.cons partL579k16h16_87 (ChainAt.cons partL579k16h16_88 (ChainAt.cons partL579k16h16_89 (ChainAt.cons partL579k16h16_90 (chainL579k16h16_91)))))))) (ChainAt.cons partL579k16h16_94 (ChainAt.cons partL579k16h16_95 (ChainAt.cons partL579k16h16_96 (ChainAt.cons partL579k16h16_97 (ChainAt.cons partL579k16h16_98 (ChainAt.cons partL579k16h16_99 (ChainAt.cons partL579k16h16_100 (chainL579k16h16_101))))))))

private theorem partL579k16h16_103 : entry false policyL579k16h16 16 16 61787 59789 4 830975 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_104 : entry false policyL579k16h16 16 16 59789 58459 4 807681 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_105 : entry false policyL579k16h16 16 16 58459 57582 4 791719 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_106 : entry false policyL579k16h16 16 16 57582 56982 4 780979 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_107 : entry false policyL579k16h16 16 16 56982 56585 4 773529 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_108 : entry false policyL579k16h16 16 16 56585 56311 4 768549 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_109 : entry false policyL579k16h16 16 16 56311 56067 4 765091 64795 86394 = true := by
  decide +kernel

private theorem partL579k16h16_111 : entry false policyL579k16h16 16 16 56067 55088 4 761995 64795 75594 = true := by
  decide +kernel

private theorem partL579k16h16_112 : entry false policyL579k16h16 16 16 55088 53434 4 609555358968 64795 75594 = true := by
  decide +kernel

private theorem partL579k16h16_113 : entry false policyL579k16h16 16 16 53434 50575 4 616589344144 64795 75594 = true := by
  decide +kernel

private theorem partL579k16h16_114 : entry false policyL579k16h16 16 16 50575 45512 4 628813316560 64795 75594 = true := by
  decide +kernel

private theorem partL579k16h16_115 : entry false policyL579k16h16 16 16 45512 36462 4 650657259810 64795 75594 = true := by
  decide +kernel

private theorem partL579k16h16_116 : entry false policyL579k16h16 16 16 36462 18999 4 419152 64795 75594 = true := by
  decide +kernel

private theorem chainL579k16h16_117 : ChainAt false policyL579k16h16 16 16 18999 64795 75594 :=
  ChainAt.close (by decide +kernel : min 75594 (Maple.exteriorCost 18999) < 64795)

private theorem chainL579k16h16_115 : ChainAt false policyL579k16h16 16 16 45512 64795 75594 :=
  ChainAt.cons partL579k16h16_115 (ChainAt.cons partL579k16h16_116 (chainL579k16h16_117))

private theorem partL579k16h16_118 : entry false policyL579k16h16 16 16 56067 54491 4 716107 75594 86394 = true := by
  decide +kernel

private theorem partL579k16h16_119 : entry false policyL579k16h16 16 16 54491 52266 4 571473264652 75594 86394 = true := by
  decide +kernel

private theorem partL579k16h16_120 : entry false policyL579k16h16 16 16 52266 48289 4 580897239938 75594 86394 = true := by
  decide +kernel

private theorem partL579k16h16_121 : entry false policyL579k16h16 16 16 48289 41042 4 597859189284 75594 86394 = true := by
  decide +kernel

private theorem partL579k16h16_122 : entry false policyL579k16h16 16 16 41042 26754 4 629171057324 75594 86394 = true := by
  decide +kernel

private theorem chainL579k16h16_123 : ChainAt false policyL579k16h16 16 16 26754 75594 86394 :=
  ChainAt.close (by decide +kernel : min 86394 (Maple.exteriorCost 26754) < 75594)

private theorem chainL579k16h16_122 : ChainAt false policyL579k16h16 16 16 41042 75594 86394 :=
  ChainAt.cons partL579k16h16_122 (chainL579k16h16_123)

private theorem chainL579k16h16_110 : ChainAt false policyL579k16h16 16 16 56067 64795 86394 :=
  ChainAt.split (mid:=75594) (ChainAt.cons partL579k16h16_111 (ChainAt.cons partL579k16h16_112 (ChainAt.cons partL579k16h16_113 (ChainAt.cons partL579k16h16_114 (chainL579k16h16_115))))) (ChainAt.cons partL579k16h16_118 (ChainAt.cons partL579k16h16_119 (ChainAt.cons partL579k16h16_120 (ChainAt.cons partL579k16h16_121 (chainL579k16h16_122)))))

private theorem chainL579k16h16_78 : ChainAt false policyL579k16h16 16 16 61787 43197 86394 :=
  ChainAt.split (mid:=64795) (ChainAt.cons partL579k16h16_79 (ChainAt.cons partL579k16h16_80 (ChainAt.cons partL579k16h16_81 (ChainAt.cons partL579k16h16_82 (chainL579k16h16_83))))) (ChainAt.cons partL579k16h16_103 (ChainAt.cons partL579k16h16_104 (ChainAt.cons partL579k16h16_105 (ChainAt.cons partL579k16h16_106 (ChainAt.cons partL579k16h16_107 (ChainAt.cons partL579k16h16_108 (ChainAt.cons partL579k16h16_109 (chainL579k16h16_110))))))))

private theorem chainL579k16h16_77 : ChainAt false policyL579k16h16 16 16 62085 43197 86394 :=
  ChainAt.cons partL579k16h16_77 (chainL579k16h16_78)

private theorem chainL579k16h16_22 : ChainAt false policyL579k16h16 16 16 67149 0 86394 :=
  ChainAt.split (mid:=43197) (ChainAt.cons partL579k16h16_23 (ChainAt.cons partL579k16h16_24 (ChainAt.cons partL579k16h16_25 (ChainAt.cons partL579k16h16_26 (chainL579k16h16_27))))) (ChainAt.cons partL579k16h16_73 (ChainAt.cons partL579k16h16_74 (ChainAt.cons partL579k16h16_75 (ChainAt.cons partL579k16h16_76 (chainL579k16h16_77)))))

private theorem partL579k16h16_124 : entry false policyL579k16h16 16 16 78930 74366 4 951919 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_125 : entry false policyL579k16h16 16 16 74366 70661 4 903321 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_126 : entry false policyL579k16h16 16 16 70661 67684 4 861339 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_127 : entry false policyL579k16h16 16 16 67684 65300 4 825645 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_128 : entry false policyL579k16h16 16 16 65300 63305 4 795577 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_129 : entry false policyL579k16h16 16 16 63305 61588 4 769245 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_130 : entry false policyL579k16h16 16 16 61588 60068 4 745609 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_131 : entry false policyL579k16h16 16 16 60068 58756 4 723833 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_132 : entry false policyL579k16h16 16 16 58756 57656 4 704315 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_133 : entry false policyL579k16h16 16 16 57656 56578 4 687377 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_134 : entry false policyL579k16h16 16 16 56578 55613 4 670215 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_135 : entry false policyL579k16h16 16 16 55613 54132 5 654329 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_136 : entry false policyL579k16h16 16 16 54132 52137 5 628865 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_137 : entry false policyL579k16h16 16 16 52137 49292 5 592107 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_138 : entry false policyL579k16h16 16 16 49292 43974 4 553017086212 86394 1000000 = true := by
  decide +kernel

private theorem partL579k16h16_139 : entry false policyL579k16h16 16 16 43974 29589 4 575742957680 86394 1000000 = true := by
  decide +kernel

private theorem chainL579k16h16_140 : ChainAt false policyL579k16h16 16 16 29589 86394 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 29589) < 86394)

private theorem chainL579k16h16_135 : ChainAt false policyL579k16h16 16 16 55613 86394 1000000 :=
  ChainAt.cons partL579k16h16_135 (ChainAt.cons partL579k16h16_136 (ChainAt.cons partL579k16h16_137 (ChainAt.cons partL579k16h16_138 (ChainAt.cons partL579k16h16_139 (chainL579k16h16_140)))))

private theorem chainL579k16h16_15 : ChainAt false policyL579k16h16 16 16 78930 0 1000000 :=
  ChainAt.split (mid:=86394) (ChainAt.cons partL579k16h16_16 (ChainAt.cons partL579k16h16_17 (ChainAt.cons partL579k16h16_18 (ChainAt.cons partL579k16h16_19 (ChainAt.cons partL579k16h16_20 (ChainAt.cons partL579k16h16_21 (chainL579k16h16_22))))))) (ChainAt.cons partL579k16h16_124 (ChainAt.cons partL579k16h16_125 (ChainAt.cons partL579k16h16_126 (ChainAt.cons partL579k16h16_127 (ChainAt.cons partL579k16h16_128 (ChainAt.cons partL579k16h16_129 (ChainAt.cons partL579k16h16_130 (ChainAt.cons partL579k16h16_131 (ChainAt.cons partL579k16h16_132 (ChainAt.cons partL579k16h16_133 (ChainAt.cons partL579k16h16_134 (chainL579k16h16_135))))))))))))

private theorem chainL579k16h16_13 : ChainAt false policyL579k16h16 16 16 79772 0 1000000 :=
  ChainAt.cons partL579k16h16_13 (ChainAt.cons partL579k16h16_14 (chainL579k16h16_15))

private theorem coverL579k16h16 : Covers false policyL579k16h16 16 16 :=
  ChainAt.cons partL579k16h16_0 (ChainAt.cons partL579k16h16_1 (ChainAt.cons partL579k16h16_2 (ChainAt.cons partL579k16h16_3 (ChainAt.cons partL579k16h16_4 (ChainAt.cons partL579k16h16_5 (ChainAt.cons partL579k16h16_6 (ChainAt.cons partL579k16h16_7 (ChainAt.cons partL579k16h16_8 (ChainAt.cons partL579k16h16_9 (ChainAt.cons partL579k16h16_10 (ChainAt.cons partL579k16h16_11 (ChainAt.cons partL579k16h16_12 (chainL579k16h16_13)))))))))))))

theorem rangeL579k16h16 : Section 579 582 16 16 :=
  section_of (p:=9576) (u:=101373) (P:=37240) coverL579k16h16 tollL579k16h16 gainL579k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
