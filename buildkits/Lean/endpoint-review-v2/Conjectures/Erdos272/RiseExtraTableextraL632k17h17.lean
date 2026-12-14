module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 632 to 633, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL632k17h17 : Mid.Policy := ⟨632, 633, 7, 4, 9723, 101396, false⟩

private theorem gainextraL632k17h17 : WorstPoint.Gram.checkGain true 16 40434 632 2 = true := by
  decide +kernel

private theorem tollextraL632k17h17 : WorstPoint.hitToll policyextraL632k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL632k17h17_0 : entry false policyextraL632k17h17 17 17 254000 148343 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_1 : entry false policyextraL632k17h17 17 17 148343 127452 4 1543815 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_2 : entry false policyextraL632k17h17 17 17 127452 116086 4 1431219 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_3 : entry false policyextraL632k17h17 17 17 116086 102989 4 1366057 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_4 : entry false policyextraL632k17h17 17 17 102989 93850 4 1286877 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_5 : entry false policyextraL632k17h17 17 17 93850 87786 4 1228599 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_6 : entry false policyextraL632k17h17 17 17 87786 83884 4 1188351 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_7 : entry false policyextraL632k17h17 17 17 83884 81321 4 1161711 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_8 : entry false policyextraL632k17h17 17 17 81321 79709 4 1143875 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_9 : entry false policyextraL632k17h17 17 17 79709 78431 4 1132513 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_10 : entry false policyextraL632k17h17 17 17 78431 77585 4 1123423 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_11 : entry false policyextraL632k17h17 17 17 77585 77035 4 1117365 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_12 : entry false policyextraL632k17h17 17 17 77035 76715 4 1113409 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_14 : entry false policyextraL632k17h17 17 17 76715 72050 4 1111101 0 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_15 : entry false policyextraL632k17h17 17 17 72050 69747 4 1076887 0 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_16 : entry false policyextraL632k17h17 17 17 69747 68392 4 1059589 0 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_17 : entry false policyextraL632k17h17 17 17 68392 67723 4 1049277 0 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_18 : entry false policyextraL632k17h17 17 17 67723 67409 4 1044147 0 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_20 : entry false policyextraL632k17h17 17 17 67409 64925 4 1041731 0 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_21 : entry false policyextraL632k17h17 17 17 64925 63662 4 1022417 0 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_22 : entry false policyextraL632k17h17 17 17 63662 62980 4 1012455 0 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_23 : entry false policyextraL632k17h17 17 17 62980 62634 4 1007035 0 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_25 : entry false policyextraL632k17h17 17 17 62634 61143 4 1004273 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_26 : entry false policyextraL632k17h17 17 17 61143 60268 5 992287 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_27 : entry false policyextraL632k17h17 17 17 60268 59673 5 985183 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_28 : entry false policyextraL632k17h17 17 17 59673 59224 5 980325 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_29 : entry false policyextraL632k17h17 17 17 59224 58871 5 976641 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_30 : entry false policyextraL632k17h17 17 17 58871 58616 5 973735 0 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_32 : entry false policyextraL632k17h17 17 17 58616 57656 5 971631 0 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_33 : entry false policyextraL632k17h17 17 17 57656 56953 5 963669 0 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_34 : entry false policyextraL632k17h17 17 17 56953 56440 5 957795 0 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_35 : entry false policyextraL632k17h17 17 17 56440 56074 5 953487 0 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_36 : entry false policyextraL632k17h17 17 17 56074 55785 5 950399 0 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_38 : entry false policyextraL632k17h17 17 17 55785 55243 5 947955 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_39 : entry false policyextraL632k17h17 17 17 55243 54519 4 943354 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_40 : entry false policyextraL632k17h17 17 17 54519 53187 4 937174 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_41 : entry false policyextraL632k17h17 17 17 53187 50696 4 925694 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_42 : entry false policyextraL632k17h17 17 17 50696 46072 4 903832 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_43 : entry false policyextraL632k17h17 17 17 46072 37401 4 861776 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_44 : entry false policyextraL632k17h17 17 17 37401 20642 4 776774 0 5232 = true := by
  decide +kernel

private theorem partextraL632k17h17_45 : entry false policyextraL632k17h17 17 17 20642 0 3 577894 0 5232 = true := by
  decide +kernel

private theorem chainextraL632k17h17_41 : ChainAt false policyextraL632k17h17 17 17 53187 0 5232 :=
  ChainAt.cons partextraL632k17h17_41 (ChainAt.cons partextraL632k17h17_42 (ChainAt.cons partextraL632k17h17_43 (ChainAt.cons partextraL632k17h17_44 (ChainAt.endAt partextraL632k17h17_45))))

private theorem partextraL632k17h17_46 : entry false policyextraL632k17h17 17 17 55785 55181 5 936061 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_47 : entry false policyextraL632k17h17 17 17 55181 54239 4 930808 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_48 : entry false policyextraL632k17h17 17 17 54239 52511 4 922554 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_49 : entry false policyextraL632k17h17 17 17 52511 49250 4 907214 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_50 : entry false policyextraL632k17h17 17 17 49250 43188 4 877524 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_51 : entry false policyextraL632k17h17 17 17 43188 31690 4 819432 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_52 : entry false policyextraL632k17h17 17 17 31690 9138 4 695790 5232 10465 = true := by
  decide +kernel

private theorem partextraL632k17h17_53 : entry false policyextraL632k17h17 17 17 9138 0 2 336870 5232 10465 = true := by
  decide +kernel

private theorem chainextraL632k17h17_49 : ChainAt false policyextraL632k17h17 17 17 52511 5232 10465 :=
  ChainAt.cons partextraL632k17h17_49 (ChainAt.cons partextraL632k17h17_50 (ChainAt.cons partextraL632k17h17_51 (ChainAt.cons partextraL632k17h17_52 (ChainAt.endAt partextraL632k17h17_53))))

private theorem chainextraL632k17h17_37 : ChainAt false policyextraL632k17h17 17 17 55785 0 10465 :=
  ChainAt.split (mid:=5232) (ChainAt.cons partextraL632k17h17_38 (ChainAt.cons partextraL632k17h17_39 (ChainAt.cons partextraL632k17h17_40 (chainextraL632k17h17_41)))) (ChainAt.cons partextraL632k17h17_46 (ChainAt.cons partextraL632k17h17_47 (ChainAt.cons partextraL632k17h17_48 (chainextraL632k17h17_49))))

private theorem partextraL632k17h17_54 : entry false policyextraL632k17h17 17 17 58616 57563 5 948563 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_55 : entry false policyextraL632k17h17 17 17 57563 56820 5 939405 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_56 : entry false policyextraL632k17h17 17 17 56820 56280 5 932889 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_57 : entry false policyextraL632k17h17 17 17 56280 55893 5 928123 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_58 : entry false policyextraL632k17h17 17 17 55893 55579 5 924691 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_59 : entry false policyextraL632k17h17 17 17 55579 55077 4 921896 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_60 : entry false policyextraL632k17h17 17 17 55077 54182 4 917412 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_61 : entry false policyextraL632k17h17 17 17 54182 52531 4 909360 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_62 : entry false policyextraL632k17h17 17 17 52531 49424 4 894312 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_63 : entry false policyextraL632k17h17 17 17 49424 43672 4 865262 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_64 : entry false policyextraL632k17h17 17 17 43672 32726 4 808650 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_65 : entry false policyextraL632k17h17 17 17 32726 11264 4 687708 10465 20931 = true := by
  decide +kernel

private theorem partextraL632k17h17_66 : entry false policyextraL632k17h17 17 17 11264 0 2 335486 10465 20931 = true := by
  decide +kernel

private theorem chainextraL632k17h17_63 : ChainAt false policyextraL632k17h17 17 17 49424 10465 20931 :=
  ChainAt.cons partextraL632k17h17_63 (ChainAt.cons partextraL632k17h17_64 (ChainAt.cons partextraL632k17h17_65 (ChainAt.endAt partextraL632k17h17_66)))

private theorem chainextraL632k17h17_31 : ChainAt false policyextraL632k17h17 17 17 58616 0 20931 :=
  ChainAt.split (mid:=10465) (ChainAt.cons partextraL632k17h17_32 (ChainAt.cons partextraL632k17h17_33 (ChainAt.cons partextraL632k17h17_34 (ChainAt.cons partextraL632k17h17_35 (ChainAt.cons partextraL632k17h17_36 (chainextraL632k17h17_37)))))) (ChainAt.cons partextraL632k17h17_54 (ChainAt.cons partextraL632k17h17_55 (ChainAt.cons partextraL632k17h17_56 (ChainAt.cons partextraL632k17h17_57 (ChainAt.cons partextraL632k17h17_58 (ChainAt.cons partextraL632k17h17_59 (ChainAt.cons partextraL632k17h17_60 (ChainAt.cons partextraL632k17h17_61 (ChainAt.cons partextraL632k17h17_62 (chainextraL632k17h17_63))))))))))

private theorem chainextraL632k17h17_27 : ChainAt false policyextraL632k17h17 17 17 60268 0 20931 :=
  ChainAt.cons partextraL632k17h17_27 (ChainAt.cons partextraL632k17h17_28 (ChainAt.cons partextraL632k17h17_29 (ChainAt.cons partextraL632k17h17_30 (chainextraL632k17h17_31))))

private theorem partextraL632k17h17_67 : entry false policyextraL632k17h17 17 17 62634 61272 5 959639 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_68 : entry false policyextraL632k17h17 17 17 61272 60263 5 947647 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_69 : entry false policyextraL632k17h17 17 17 60263 59561 5 938659 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_70 : entry false policyextraL632k17h17 17 17 59561 59016 5 932353 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_71 : entry false policyextraL632k17h17 17 17 59016 58542 5 927425 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_72 : entry false policyextraL632k17h17 17 17 58542 58205 5 923117 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_73 : entry false policyextraL632k17h17 17 17 58205 57975 5 920041 20931 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_75 : entry false policyextraL632k17h17 17 17 57975 56936 5 917935 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_76 : entry false policyextraL632k17h17 17 17 56936 56140 5 908361 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_77 : entry false policyextraL632k17h17 17 17 56140 55515 5 900953 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_78 : entry false policyextraL632k17h17 17 17 55515 54564 4 895090 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_79 : entry false policyextraL632k17h17 17 17 54564 52829 4 886092 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_80 : entry false policyextraL632k17h17 17 17 52829 49588 4 869422 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_81 : entry false policyextraL632k17h17 17 17 49588 43564 4 837346 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_82 : entry false policyextraL632k17h17 17 17 43564 32086 4 773986 20931 31396 = true := by
  decide +kernel

private theorem partextraL632k17h17_83 : entry false policyextraL632k17h17 17 17 32086 9424 4 634708 20931 31396 = true := by
  decide +kernel

private theorem chainextraL632k17h17_84 : ChainAt false policyextraL632k17h17 17 17 9424 20931 31396 :=
  ChainAt.close (by decide +kernel : min 31396 (Maple.exteriorCost 9424) < 20931)

private theorem chainextraL632k17h17_83 : ChainAt false policyextraL632k17h17 17 17 32086 20931 31396 :=
  ChainAt.cons partextraL632k17h17_83 (chainextraL632k17h17_84)

private theorem partextraL632k17h17_85 : entry false policyextraL632k17h17 17 17 57975 56652 5 890843 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_86 : entry false policyextraL632k17h17 17 17 56652 55645 5 877909 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_87 : entry false policyextraL632k17h17 17 17 55645 54337 4 867924 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_88 : entry false policyextraL632k17h17 17 17 54337 51948 4 854768 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_89 : entry false policyextraL632k17h17 17 17 51948 47437 4 830154 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_90 : entry false policyextraL632k17h17 17 17 47437 38951 4 781372 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_91 : entry false policyextraL632k17h17 17 17 38951 22561 4 679174 31396 41862 = true := by
  decide +kernel

private theorem partextraL632k17h17_92 : entry false policyextraL632k17h17 17 17 22561 0 3 403262 31396 41862 = true := by
  decide +kernel

private theorem chainextraL632k17h17_74 : ChainAt false policyextraL632k17h17 17 17 57975 20931 41862 :=
  ChainAt.split (mid:=31396) (ChainAt.cons partextraL632k17h17_75 (ChainAt.cons partextraL632k17h17_76 (ChainAt.cons partextraL632k17h17_77 (ChainAt.cons partextraL632k17h17_78 (ChainAt.cons partextraL632k17h17_79 (ChainAt.cons partextraL632k17h17_80 (ChainAt.cons partextraL632k17h17_81 (ChainAt.cons partextraL632k17h17_82 (chainextraL632k17h17_83))))))))) (ChainAt.cons partextraL632k17h17_85 (ChainAt.cons partextraL632k17h17_86 (ChainAt.cons partextraL632k17h17_87 (ChainAt.cons partextraL632k17h17_88 (ChainAt.cons partextraL632k17h17_89 (ChainAt.cons partextraL632k17h17_90 (ChainAt.cons partextraL632k17h17_91 (ChainAt.endAt partextraL632k17h17_92))))))))

private theorem chainextraL632k17h17_69 : ChainAt false policyextraL632k17h17 17 17 60263 20931 41862 :=
  ChainAt.cons partextraL632k17h17_69 (ChainAt.cons partextraL632k17h17_70 (ChainAt.cons partextraL632k17h17_71 (ChainAt.cons partextraL632k17h17_72 (ChainAt.cons partextraL632k17h17_73 (chainextraL632k17h17_74)))))

private theorem chainextraL632k17h17_24 : ChainAt false policyextraL632k17h17 17 17 62634 0 41862 :=
  ChainAt.split (mid:=20931) (ChainAt.cons partextraL632k17h17_25 (ChainAt.cons partextraL632k17h17_26 (chainextraL632k17h17_27))) (ChainAt.cons partextraL632k17h17_67 (ChainAt.cons partextraL632k17h17_68 (chainextraL632k17h17_69)))

private theorem partextraL632k17h17_93 : entry false policyextraL632k17h17 17 17 67409 65428 4 953331 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_94 : entry false policyextraL632k17h17 17 17 65428 64345 4 934843 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_95 : entry false policyextraL632k17h17 17 17 64345 63679 4 924561 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_96 : entry false policyextraL632k17h17 17 17 63679 63194 5 918177 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_97 : entry false policyextraL632k17h17 17 17 63194 62829 5 913495 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_98 : entry false policyextraL632k17h17 17 17 62829 62591 5 909955 41862 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_100 : entry false policyextraL632k17h17 17 17 62591 60848 5 907639 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_101 : entry false policyextraL632k17h17 17 17 60848 59512 5 890469 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_102 : entry false policyextraL632k17h17 17 17 59512 58396 5 877057 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_103 : entry false policyextraL632k17h17 17 17 58396 57478 5 865675 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_104 : entry false policyextraL632k17h17 17 17 57478 56774 5 856187 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_105 : entry false policyextraL632k17h17 17 17 56774 56226 5 848831 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_106 : entry false policyextraL632k17h17 17 17 56226 55621 4 843054 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_107 : entry false policyextraL632k17h17 17 17 55621 54463 4 836624 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_108 : entry false policyextraL632k17h17 17 17 54463 52339 4 824164 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_109 : entry false policyextraL632k17h17 17 17 52339 48330 4 800744 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_110 : entry false policyextraL632k17h17 17 17 48330 40763 4 754304 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_111 : entry false policyextraL632k17h17 17 17 40763 26025 4 656418 41862 62793 = true := by
  decide +kernel

private theorem partextraL632k17h17_112 : entry false policyextraL632k17h17 17 17 26025 0 3 384438 41862 62793 = true := by
  decide +kernel

private theorem chainextraL632k17h17_100 : ChainAt false policyextraL632k17h17 17 17 62591 41862 62793 :=
  ChainAt.cons partextraL632k17h17_100 (ChainAt.cons partextraL632k17h17_101 (ChainAt.cons partextraL632k17h17_102 (ChainAt.cons partextraL632k17h17_103 (ChainAt.cons partextraL632k17h17_104 (ChainAt.cons partextraL632k17h17_105 (ChainAt.cons partextraL632k17h17_106 (ChainAt.cons partextraL632k17h17_107 (ChainAt.cons partextraL632k17h17_108 (ChainAt.cons partextraL632k17h17_109 (ChainAt.cons partextraL632k17h17_110 (ChainAt.cons partextraL632k17h17_111 (ChainAt.endAt partextraL632k17h17_112))))))))))))

private theorem partextraL632k17h17_113 : entry false policyextraL632k17h17 17 17 62591 59926 5 846343 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_114 : entry false policyextraL632k17h17 17 17 59926 57772 5 815989 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_115 : entry false policyextraL632k17h17 17 17 57772 55781 5 790437 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_116 : entry false policyextraL632k17h17 17 17 55781 53490 4 765908 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_117 : entry false policyextraL632k17h17 17 17 53490 49110 4 736462 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_118 : entry false policyextraL632k17h17 17 17 49110 40679 4 675768 62793 83725 = true := by
  decide +kernel

private theorem partextraL632k17h17_119 : entry false policyextraL632k17h17 17 17 40679 23691 4 534116 62793 83725 = true := by
  decide +kernel

private theorem chainextraL632k17h17_120 : ChainAt false policyextraL632k17h17 17 17 23691 62793 83725 :=
  ChainAt.close (by decide +kernel : min 83725 (Maple.exteriorCost 23691) < 62793)

private theorem chainextraL632k17h17_113 : ChainAt false policyextraL632k17h17 17 17 62591 62793 83725 :=
  ChainAt.cons partextraL632k17h17_113 (ChainAt.cons partextraL632k17h17_114 (ChainAt.cons partextraL632k17h17_115 (ChainAt.cons partextraL632k17h17_116 (ChainAt.cons partextraL632k17h17_117 (ChainAt.cons partextraL632k17h17_118 (ChainAt.cons partextraL632k17h17_119 (chainextraL632k17h17_120)))))))

private theorem chainextraL632k17h17_99 : ChainAt false policyextraL632k17h17 17 17 62591 41862 83725 :=
  ChainAt.split (mid:=62793) (chainextraL632k17h17_100) (chainextraL632k17h17_113)

private theorem chainextraL632k17h17_19 : ChainAt false policyextraL632k17h17 17 17 67409 0 83725 :=
  ChainAt.split (mid:=41862) (ChainAt.cons partextraL632k17h17_20 (ChainAt.cons partextraL632k17h17_21 (ChainAt.cons partextraL632k17h17_22 (ChainAt.cons partextraL632k17h17_23 (chainextraL632k17h17_24))))) (ChainAt.cons partextraL632k17h17_93 (ChainAt.cons partextraL632k17h17_94 (ChainAt.cons partextraL632k17h17_95 (ChainAt.cons partextraL632k17h17_96 (ChainAt.cons partextraL632k17h17_97 (ChainAt.cons partextraL632k17h17_98 (chainextraL632k17h17_99)))))))

private theorem partextraL632k17h17_121 : entry false policyextraL632k17h17 17 17 76715 72603 4 935949 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_122 : entry false policyextraL632k17h17 17 17 72603 69617 4 891685 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_123 : entry false policyextraL632k17h17 17 17 69617 67402 4 857755 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_124 : entry false policyextraL632k17h17 17 17 67402 65387 5 831463 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_125 : entry false policyextraL632k17h17 17 17 65387 63121 5 806601 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_126 : entry false policyextraL632k17h17 17 17 63121 60748 5 777427 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_127 : entry false policyextraL632k17h17 17 17 60748 58232 5 745289 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_128 : entry false policyextraL632k17h17 17 17 58232 55349 5 709123 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_129 : entry false policyextraL632k17h17 17 17 55349 51422 4 664436 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_130 : entry false policyextraL632k17h17 17 17 51422 43040 4 596082 83725 1000000 = true := by
  decide +kernel

private theorem partextraL632k17h17_131 : entry false policyextraL632k17h17 17 17 43040 23998 4 387168 83725 1000000 = true := by
  decide +kernel

private theorem chainextraL632k17h17_132 : ChainAt false policyextraL632k17h17 17 17 23998 83725 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23998) < 83725)

private theorem chainextraL632k17h17_13 : ChainAt false policyextraL632k17h17 17 17 76715 0 1000000 :=
  ChainAt.split (mid:=83725) (ChainAt.cons partextraL632k17h17_14 (ChainAt.cons partextraL632k17h17_15 (ChainAt.cons partextraL632k17h17_16 (ChainAt.cons partextraL632k17h17_17 (ChainAt.cons partextraL632k17h17_18 (chainextraL632k17h17_19)))))) (ChainAt.cons partextraL632k17h17_121 (ChainAt.cons partextraL632k17h17_122 (ChainAt.cons partextraL632k17h17_123 (ChainAt.cons partextraL632k17h17_124 (ChainAt.cons partextraL632k17h17_125 (ChainAt.cons partextraL632k17h17_126 (ChainAt.cons partextraL632k17h17_127 (ChainAt.cons partextraL632k17h17_128 (ChainAt.cons partextraL632k17h17_129 (ChainAt.cons partextraL632k17h17_130 (ChainAt.cons partextraL632k17h17_131 (chainextraL632k17h17_132))))))))))))

private theorem coverextraL632k17h17 : Covers false policyextraL632k17h17 17 17 :=
  ChainAt.cons partextraL632k17h17_0 (ChainAt.cons partextraL632k17h17_1 (ChainAt.cons partextraL632k17h17_2 (ChainAt.cons partextraL632k17h17_3 (ChainAt.cons partextraL632k17h17_4 (ChainAt.cons partextraL632k17h17_5 (ChainAt.cons partextraL632k17h17_6 (ChainAt.cons partextraL632k17h17_7 (ChainAt.cons partextraL632k17h17_8 (ChainAt.cons partextraL632k17h17_9 (ChainAt.cons partextraL632k17h17_10 (ChainAt.cons partextraL632k17h17_11 (ChainAt.cons partextraL632k17h17_12 (chainextraL632k17h17_13)))))))))))))

theorem rangeextraL632k17h17 : Section 632 633 17 17 :=
  section_of (p:=9723) (u:=101396) (P:=40434) coverextraL632k17h17 tollextraL632k17h17 gainextraL632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
