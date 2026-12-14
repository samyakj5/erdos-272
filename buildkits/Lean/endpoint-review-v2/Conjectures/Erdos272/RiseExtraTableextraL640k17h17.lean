module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 640 to 646, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL640k17h17 : Mid.Policy := ⟨640, 646, 7, 4, 9618, 101037, false⟩

private theorem gainextraL640k17h17 : WorstPoint.Gram.checkGain true 16 40308 640 7 = true := by
  decide +kernel

private theorem tollextraL640k17h17 : WorstPoint.hitToll policyextraL640k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL640k17h17_0 : entry false policyextraL640k17h17 17 17 254000 148472 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_1 : entry false policyextraL640k17h17 17 17 148472 127085 4 1544485 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_2 : entry false policyextraL640k17h17 17 17 127085 115616 4 1429161 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_3 : entry false policyextraL640k17h17 17 17 115616 102074 4 1363297 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_4 : entry false policyextraL640k17h17 17 17 102074 92432 4 1281163 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_5 : entry false policyextraL640k17h17 17 17 92432 86181 4 1219307 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_6 : entry false policyextraL640k17h17 17 17 86181 82012 4 1177467 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_7 : entry false policyextraL640k17h17 17 17 82012 79298 4 1148711 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_8 : entry false policyextraL640k17h17 17 17 79298 77565 4 1129599 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_9 : entry false policyextraL640k17h17 17 17 77565 76171 4 1117221 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_10 : entry false policyextraL640k17h17 17 17 76171 75289 4 1107165 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_11 : entry false policyextraL640k17h17 17 17 75289 74733 4 1100755 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_12 : entry false policyextraL640k17h17 17 17 74733 74408 4 1096695 0 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_14 : entry false policyextraL640k17h17 17 17 74408 69850 4 1094315 0 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_15 : entry false policyextraL640k17h17 17 17 69850 67448 4 1060369 0 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_16 : entry false policyextraL640k17h17 17 17 67448 66126 4 1042033 0 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_17 : entry false policyextraL640k17h17 17 17 66126 65492 4 1031801 0 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_18 : entry false policyextraL640k17h17 17 17 65492 65154 4 1026859 0 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_20 : entry false policyextraL640k17h17 17 17 65154 62715 4 1024213 0 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_21 : entry false policyextraL640k17h17 17 17 62715 61416 4 1004921 0 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_22 : entry false policyextraL640k17h17 17 17 61416 60762 4 994493 0 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_23 : entry false policyextraL640k17h17 17 17 60762 60414 4 989199 0 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_25 : entry false policyextraL640k17h17 17 17 60414 58925 5 986373 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_26 : entry false policyextraL640k17h17 17 17 58925 57871 5 974181 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_27 : entry false policyextraL640k17h17 17 17 57871 57050 5 965457 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_28 : entry false policyextraL640k17h17 17 17 57050 56466 5 958607 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_29 : entry false policyextraL640k17h17 17 17 56466 56050 5 953705 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_30 : entry false policyextraL640k17h17 17 17 56050 55760 5 950197 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_31 : entry false policyextraL640k17h17 17 17 55760 55524 5 947745 0 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_33 : entry false policyextraL640k17h17 17 17 55524 54626 5 945743 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_34 : entry false policyextraL640k17h17 17 17 54626 53926 5 938091 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_35 : entry false policyextraL640k17h17 17 17 53926 53448 5 932081 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_36 : entry false policyextraL640k17h17 17 17 53448 53053 4 927954 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_37 : entry false policyextraL640k17h17 17 17 53053 52346 4 924530 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_38 : entry false policyextraL640k17h17 17 17 52346 50983 4 918370 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_39 : entry false policyextraL640k17h17 17 17 50983 48408 4 906378 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_40 : entry false policyextraL640k17h17 17 17 48408 43606 4 883274 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_41 : entry false policyextraL640k17h17 17 17 43606 34373 4 838482 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_42 : entry false policyextraL640k17h17 17 17 34373 16224 4 744800 0 10120 = true := by
  decide +kernel

private theorem partextraL640k17h17_43 : entry false policyextraL640k17h17 17 17 16224 0 2 512694 0 10120 = true := by
  decide +kernel

private theorem chainextraL640k17h17_41 : ChainAt false policyextraL640k17h17 17 17 43606 0 10120 :=
  ChainAt.cons partextraL640k17h17_41 (ChainAt.cons partextraL640k17h17_42 (ChainAt.endAt partextraL640k17h17_43))

private theorem partextraL640k17h17_44 : entry false policyextraL640k17h17 17 17 55524 54540 5 922237 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_45 : entry false policyextraL640k17h17 17 17 54540 53770 5 913437 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_46 : entry false policyextraL640k17h17 17 17 53770 53216 5 906487 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_47 : entry false policyextraL640k17h17 17 17 53216 52284 4 901454 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_48 : entry false policyextraL640k17h17 17 17 52284 50514 4 892920 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_49 : entry false policyextraL640k17h17 17 17 50514 47164 4 876478 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_50 : entry false policyextraL640k17h17 17 17 47164 40830 4 844460 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_51 : entry false policyextraL640k17h17 17 17 40830 28598 4 780230 10120 20240 = true := by
  decide +kernel

private theorem partextraL640k17h17_52 : entry false policyextraL640k17h17 17 17 28598 4049 4 637458 10120 20240 = true := by
  decide +kernel

private theorem chainextraL640k17h17_53 : ChainAt false policyextraL640k17h17 17 17 4049 10120 20240 :=
  ChainAt.close (by decide +kernel : min 20240 (Maple.exteriorCost 4049) < 10120)

private theorem chainextraL640k17h17_52 : ChainAt false policyextraL640k17h17 17 17 28598 10120 20240 :=
  ChainAt.cons partextraL640k17h17_52 (chainextraL640k17h17_53)

private theorem chainextraL640k17h17_32 : ChainAt false policyextraL640k17h17 17 17 55524 0 20240 :=
  ChainAt.split (mid:=10120) (ChainAt.cons partextraL640k17h17_33 (ChainAt.cons partextraL640k17h17_34 (ChainAt.cons partextraL640k17h17_35 (ChainAt.cons partextraL640k17h17_36 (ChainAt.cons partextraL640k17h17_37 (ChainAt.cons partextraL640k17h17_38 (ChainAt.cons partextraL640k17h17_39 (ChainAt.cons partextraL640k17h17_40 (chainextraL640k17h17_41))))))))) (ChainAt.cons partextraL640k17h17_44 (ChainAt.cons partextraL640k17h17_45 (ChainAt.cons partextraL640k17h17_46 (ChainAt.cons partextraL640k17h17_47 (ChainAt.cons partextraL640k17h17_48 (ChainAt.cons partextraL640k17h17_49 (ChainAt.cons partextraL640k17h17_50 (ChainAt.cons partextraL640k17h17_51 (chainextraL640k17h17_52)))))))))

private theorem chainextraL640k17h17_27 : ChainAt false policyextraL640k17h17 17 17 57871 0 20240 :=
  ChainAt.cons partextraL640k17h17_27 (ChainAt.cons partextraL640k17h17_28 (ChainAt.cons partextraL640k17h17_29 (ChainAt.cons partextraL640k17h17_30 (ChainAt.cons partextraL640k17h17_31 (chainextraL640k17h17_32)))))

private theorem partextraL640k17h17_54 : entry false policyextraL640k17h17 17 17 60414 58847 5 941647 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_55 : entry false policyextraL640k17h17 17 17 58847 57698 5 927577 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_56 : entry false policyextraL640k17h17 17 17 57698 56782 5 917115 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_57 : entry false policyextraL640k17h17 17 17 56782 56095 5 908685 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_58 : entry false policyextraL640k17h17 17 17 56095 55581 5 902309 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_59 : entry false policyextraL640k17h17 17 17 55581 55214 5 897505 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_60 : entry false policyextraL640k17h17 17 17 55214 54893 5 894059 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_61 : entry false policyextraL640k17h17 17 17 54893 54645 5 891035 20240 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_63 : entry false policyextraL640k17h17 17 17 54645 53622 5 888691 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_64 : entry false policyextraL640k17h17 17 17 53622 52624 4 878948 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_65 : entry false policyextraL640k17h17 17 17 52624 50741 4 869334 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_66 : entry false policyextraL640k17h17 17 17 50741 47181 4 850882 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_67 : entry false policyextraL640k17h17 17 17 47181 40434 4 814794 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_68 : entry false policyextraL640k17h17 17 17 40434 27361 4 741294 20240 30360 = true := by
  decide +kernel

private theorem partextraL640k17h17_69 : entry false policyextraL640k17h17 17 17 27361 840 4 570458 20240 30360 = true := by
  decide +kernel

private theorem chainextraL640k17h17_70 : ChainAt false policyextraL640k17h17 17 17 840 20240 30360 :=
  ChainAt.close (by decide +kernel : min 30360 (Maple.exteriorCost 840) < 20240)

private theorem partextraL640k17h17_71 : entry false policyextraL640k17h17 17 17 54645 53300 5 860871 30360 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_72 : entry false policyextraL640k17h17 17 17 53300 51536 4 847252 30360 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_73 : entry false policyextraL640k17h17 17 17 51536 48196 4 829024 30360 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_74 : entry false policyextraL640k17h17 17 17 48196 41841 4 793266 30360 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_75 : entry false policyextraL640k17h17 17 17 41841 29598 4 719866 30360 40481 = true := by
  decide +kernel

private theorem partextraL640k17h17_76 : entry false policyextraL640k17h17 17 17 29598 4722 4 548044 30360 40481 = true := by
  decide +kernel

private theorem chainextraL640k17h17_77 : ChainAt false policyextraL640k17h17 17 17 4722 30360 40481 :=
  ChainAt.close (by decide +kernel : min 40481 (Maple.exteriorCost 4722) < 30360)

private theorem chainextraL640k17h17_62 : ChainAt false policyextraL640k17h17 17 17 54645 20240 40481 :=
  ChainAt.split (mid:=30360) (ChainAt.cons partextraL640k17h17_63 (ChainAt.cons partextraL640k17h17_64 (ChainAt.cons partextraL640k17h17_65 (ChainAt.cons partextraL640k17h17_66 (ChainAt.cons partextraL640k17h17_67 (ChainAt.cons partextraL640k17h17_68 (ChainAt.cons partextraL640k17h17_69 (chainextraL640k17h17_70)))))))) (ChainAt.cons partextraL640k17h17_71 (ChainAt.cons partextraL640k17h17_72 (ChainAt.cons partextraL640k17h17_73 (ChainAt.cons partextraL640k17h17_74 (ChainAt.cons partextraL640k17h17_75 (ChainAt.cons partextraL640k17h17_76 (chainextraL640k17h17_77)))))))

private theorem chainextraL640k17h17_56 : ChainAt false policyextraL640k17h17 17 17 57698 20240 40481 :=
  ChainAt.cons partextraL640k17h17_56 (ChainAt.cons partextraL640k17h17_57 (ChainAt.cons partextraL640k17h17_58 (ChainAt.cons partextraL640k17h17_59 (ChainAt.cons partextraL640k17h17_60 (ChainAt.cons partextraL640k17h17_61 (chainextraL640k17h17_62))))))

private theorem chainextraL640k17h17_24 : ChainAt false policyextraL640k17h17 17 17 60414 0 40481 :=
  ChainAt.split (mid:=20240) (ChainAt.cons partextraL640k17h17_25 (ChainAt.cons partextraL640k17h17_26 (chainextraL640k17h17_27))) (ChainAt.cons partextraL640k17h17_54 (ChainAt.cons partextraL640k17h17_55 (chainextraL640k17h17_56)))

private theorem partextraL640k17h17_78 : entry false policyextraL640k17h17 17 17 65154 63163 4 935733 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_79 : entry false policyextraL640k17h17 17 17 63163 61990 4 916819 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_80 : entry false policyextraL640k17h17 17 17 61990 61118 5 905473 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_81 : entry false policyextraL640k17h17 17 17 61118 60457 5 896933 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_82 : entry false policyextraL640k17h17 17 17 60457 59906 5 890401 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_83 : entry false policyextraL640k17h17 17 17 59906 59511 5 884915 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_84 : entry false policyextraL640k17h17 17 17 59511 59233 5 880959 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_85 : entry false policyextraL640k17h17 17 17 59233 59001 5 878163 40481 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_87 : entry false policyextraL640k17h17 17 17 59001 57320 5 875823 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_88 : entry false policyextraL640k17h17 17 17 57320 55913 5 858649 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_89 : entry false policyextraL640k17h17 17 17 55913 54780 5 843977 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_90 : entry false policyextraL640k17h17 17 17 54780 53880 5 831951 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_91 : entry false policyextraL640k17h17 17 17 53880 52782 4 822260 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_92 : entry false policyextraL640k17h17 17 17 52782 50695 4 810262 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_93 : entry false policyextraL640k17h17 17 17 50695 46690 4 786892 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_94 : entry false policyextraL640k17h17 17 17 46690 38989 4 739714 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_95 : entry false policyextraL640k17h17 17 17 38989 23834 4 637816 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_96 : entry false policyextraL640k17h17 17 17 23834 0 3 337246 40481 60722 = true := by
  decide +kernel

private theorem partextraL640k17h17_97 : entry false policyextraL640k17h17 17 17 59001 56317 5 812387 60722 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_98 : entry false policyextraL640k17h17 17 17 56317 53901 5 780423 60722 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_99 : entry false policyextraL640k17h17 17 17 53901 51528 4 750256 60722 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_100 : entry false policyextraL640k17h17 17 17 51528 46892 4 719136 60722 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_101 : entry false policyextraL640k17h17 17 17 46892 37737 4 653082 60722 80963 = true := by
  decide +kernel

private theorem partextraL640k17h17_102 : entry false policyextraL640k17h17 17 17 37737 18784 4 489014 60722 80963 = true := by
  decide +kernel

private theorem chainextraL640k17h17_103 : ChainAt false policyextraL640k17h17 17 17 18784 60722 80963 :=
  ChainAt.close (by decide +kernel : min 80963 (Maple.exteriorCost 18784) < 60722)

private theorem chainextraL640k17h17_86 : ChainAt false policyextraL640k17h17 17 17 59001 40481 80963 :=
  ChainAt.split (mid:=60722) (ChainAt.cons partextraL640k17h17_87 (ChainAt.cons partextraL640k17h17_88 (ChainAt.cons partextraL640k17h17_89 (ChainAt.cons partextraL640k17h17_90 (ChainAt.cons partextraL640k17h17_91 (ChainAt.cons partextraL640k17h17_92 (ChainAt.cons partextraL640k17h17_93 (ChainAt.cons partextraL640k17h17_94 (ChainAt.cons partextraL640k17h17_95 (ChainAt.endAt partextraL640k17h17_96)))))))))) (ChainAt.cons partextraL640k17h17_97 (ChainAt.cons partextraL640k17h17_98 (ChainAt.cons partextraL640k17h17_99 (ChainAt.cons partextraL640k17h17_100 (ChainAt.cons partextraL640k17h17_101 (ChainAt.cons partextraL640k17h17_102 (chainextraL640k17h17_103)))))))

private theorem chainextraL640k17h17_85 : ChainAt false policyextraL640k17h17 17 17 59233 40481 80963 :=
  ChainAt.cons partextraL640k17h17_85 (chainextraL640k17h17_86)

private theorem chainextraL640k17h17_19 : ChainAt false policyextraL640k17h17 17 17 65154 0 80963 :=
  ChainAt.split (mid:=40481) (ChainAt.cons partextraL640k17h17_20 (ChainAt.cons partextraL640k17h17_21 (ChainAt.cons partextraL640k17h17_22 (ChainAt.cons partextraL640k17h17_23 (chainextraL640k17h17_24))))) (ChainAt.cons partextraL640k17h17_78 (ChainAt.cons partextraL640k17h17_79 (ChainAt.cons partextraL640k17h17_80 (ChainAt.cons partextraL640k17h17_81 (ChainAt.cons partextraL640k17h17_82 (ChainAt.cons partextraL640k17h17_83 (ChainAt.cons partextraL640k17h17_84 (chainextraL640k17h17_85))))))))

private theorem partextraL640k17h17_104 : entry false policyextraL640k17h17 17 17 74408 70307 4 919479 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_105 : entry false policyextraL640k17h17 17 17 70307 67287 4 874655 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_106 : entry false policyextraL640k17h17 17 17 67287 64837 5 839745 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_107 : entry false policyextraL640k17h17 17 17 64837 62487 5 810037 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_108 : entry false policyextraL640k17h17 17 17 62487 59767 5 780195 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_109 : entry false policyextraL640k17h17 17 17 59767 56906 5 743737 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_110 : entry false policyextraL640k17h17 17 17 56906 53722 5 702727 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_111 : entry false policyextraL640k17h17 17 17 53722 49910 4 653050 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_112 : entry false policyextraL640k17h17 17 17 49910 41669 4 585932 80963 1000000 = true := by
  decide +kernel

private theorem partextraL640k17h17_113 : entry false policyextraL640k17h17 17 17 41669 22682 4 377778 80963 1000000 = true := by
  decide +kernel

private theorem chainextraL640k17h17_114 : ChainAt false policyextraL640k17h17 17 17 22682 80963 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 22682) < 80963)

private theorem chainextraL640k17h17_13 : ChainAt false policyextraL640k17h17 17 17 74408 0 1000000 :=
  ChainAt.split (mid:=80963) (ChainAt.cons partextraL640k17h17_14 (ChainAt.cons partextraL640k17h17_15 (ChainAt.cons partextraL640k17h17_16 (ChainAt.cons partextraL640k17h17_17 (ChainAt.cons partextraL640k17h17_18 (chainextraL640k17h17_19)))))) (ChainAt.cons partextraL640k17h17_104 (ChainAt.cons partextraL640k17h17_105 (ChainAt.cons partextraL640k17h17_106 (ChainAt.cons partextraL640k17h17_107 (ChainAt.cons partextraL640k17h17_108 (ChainAt.cons partextraL640k17h17_109 (ChainAt.cons partextraL640k17h17_110 (ChainAt.cons partextraL640k17h17_111 (ChainAt.cons partextraL640k17h17_112 (ChainAt.cons partextraL640k17h17_113 (chainextraL640k17h17_114)))))))))))

private theorem coverextraL640k17h17 : Covers false policyextraL640k17h17 17 17 :=
  ChainAt.cons partextraL640k17h17_0 (ChainAt.cons partextraL640k17h17_1 (ChainAt.cons partextraL640k17h17_2 (ChainAt.cons partextraL640k17h17_3 (ChainAt.cons partextraL640k17h17_4 (ChainAt.cons partextraL640k17h17_5 (ChainAt.cons partextraL640k17h17_6 (ChainAt.cons partextraL640k17h17_7 (ChainAt.cons partextraL640k17h17_8 (ChainAt.cons partextraL640k17h17_9 (ChainAt.cons partextraL640k17h17_10 (ChainAt.cons partextraL640k17h17_11 (ChainAt.cons partextraL640k17h17_12 (chainextraL640k17h17_13)))))))))))))

theorem rangeextraL640k17h17 : Section 640 646 17 17 :=
  section_of (p:=9618) (u:=101037) (P:=40308) coverextraL640k17h17 tollextraL640k17h17 gainextraL640k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
