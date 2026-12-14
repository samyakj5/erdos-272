module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 590 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP590k17h17 : Mid.Policy := ⟨590, 603, 29, 17, 10044, 98332, false⟩

private theorem gainextraP590k17h17 : WorstPoint.Gram.checkGain false 17 34946 590 14 = true := by
  decide +kernel

private theorem tollextraP590k17h17 : WorstPoint.crestToll policyextraP590k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP590k17h17_0 : entry false policyextraP590k17h17 17 17 254000 165634 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_1 : entry false policyextraP590k17h17 17 17 165634 141525 4 1631929 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_2 : entry false policyextraP590k17h17 17 17 141525 128659 4 1508795 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_3 : entry false policyextraP590k17h17 17 17 128659 121790 4 1438765 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_4 : entry false policyextraP590k17h17 17 17 121790 111090 4 1399939 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_5 : entry false policyextraP590k17h17 17 17 111090 101794 4 1337209 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_6 : entry false policyextraP590k17h17 17 17 101794 95521 4 1280209 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_7 : entry false policyextraP590k17h17 17 17 95521 91380 4 1240261 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_8 : entry false policyextraP590k17h17 17 17 91380 88543 4 1213167 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_9 : entry false policyextraP590k17h17 17 17 88543 86766 4 1194249 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_10 : entry false policyextraP590k17h17 17 17 86766 85567 4 1182245 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_11 : entry false policyextraP590k17h17 17 17 85567 84891 4 1174075 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_12 : entry false policyextraP590k17h17 17 17 84891 84474 4 1169445 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_13 : entry false policyextraP590k17h17 17 17 84474 84199 4 1166579 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_15 : entry false policyextraP590k17h17 17 17 84199 78923 4 1164685 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_16 : entry false policyextraP590k17h17 17 17 78923 76393 4 1127731 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_17 : entry false policyextraP590k17h17 17 17 76393 75038 5 1109573 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_18 : entry false policyextraP590k17h17 17 17 75038 74143 5 1099725 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_19 : entry false policyextraP590k17h17 17 17 74143 73593 5 1093171 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_20 : entry false policyextraP590k17h17 17 17 73593 73177 5 1089123 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_21 : entry false policyextraP590k17h17 17 17 73177 72812 5 1086051 0 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_23 : entry false policyextraP590k17h17 17 17 72812 69715 5 1083349 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_24 : entry false policyextraP590k17h17 17 17 69715 67727 5 1060145 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_25 : entry false policyextraP590k17h17 17 17 67727 66440 5 1044979 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_26 : entry false policyextraP590k17h17 17 17 66440 65556 5 1035041 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_27 : entry false policyextraP590k17h17 17 17 65556 64977 5 1028159 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_28 : entry false policyextraP590k17h17 17 17 64977 64570 5 1023625 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_29 : entry false policyextraP590k17h17 17 17 64570 64268 5 1020427 0 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_31 : entry false policyextraP590k17h17 17 17 64268 61962 4 809553827598 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_32 : entry false policyextraP590k17h17 17 17 61962 58416 4 819513819200 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_33 : entry false policyextraP590k17h17 17 17 58416 53033 4 834935805712 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_34 : entry false policyextraP590k17h17 17 17 53033 44860 4 858597783752 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_35 : entry false policyextraP590k17h17 17 17 44860 32332 4 895129746336 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_36 : entry false policyextraP590k17h17 17 17 32332 12791 4 952637675882 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_37 : entry false policyextraP590k17h17 17 17 12791 0 2 456390 0 23203 = true := by
  decide +kernel

private theorem partextraP590k17h17_38 : entry false policyextraP590k17h17 17 17 64268 62674 5 969547 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_39 : entry false policyextraP590k17h17 17 17 62674 61648 5 955567 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_40 : entry false policyextraP590k17h17 17 17 61648 60077 4 731593678044 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_41 : entry false policyextraP590k17h17 17 17 60077 57781 4 738315670628 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_42 : entry false policyextraP590k17h17 17 17 57781 54364 4 748181659416 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_43 : entry false policyextraP590k17h17 17 17 54364 49186 4 762963641834 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_44 : entry false policyextraP590k17h17 17 17 49186 41376 4 785593612856 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_45 : entry false policyextraP590k17h17 17 17 41376 29498 4 820269562444 23203 46407 = true := by
  decide +kernel

private theorem partextraP590k17h17_46 : entry false policyextraP590k17h17 17 17 29498 8343 4 587526 23203 46407 = true := by
  decide +kernel

private theorem chainextraP590k17h17_47 : ChainAt false policyextraP590k17h17 17 17 8343 23203 46407 :=
  ChainAt.close (by decide +kernel : min 46407 (Maple.exteriorCost 8343) < 23203)

private theorem chainextraP590k17h17_30 : ChainAt false policyextraP590k17h17 17 17 64268 0 46407 :=
  ChainAt.split (mid:=23203) (ChainAt.cons partextraP590k17h17_31 (ChainAt.cons partextraP590k17h17_32 (ChainAt.cons partextraP590k17h17_33 (ChainAt.cons partextraP590k17h17_34 (ChainAt.cons partextraP590k17h17_35 (ChainAt.cons partextraP590k17h17_36 (ChainAt.endAt partextraP590k17h17_37))))))) (ChainAt.cons partextraP590k17h17_38 (ChainAt.cons partextraP590k17h17_39 (ChainAt.cons partextraP590k17h17_40 (ChainAt.cons partextraP590k17h17_41 (ChainAt.cons partextraP590k17h17_42 (ChainAt.cons partextraP590k17h17_43 (ChainAt.cons partextraP590k17h17_44 (ChainAt.cons partextraP590k17h17_45 (ChainAt.cons partextraP590k17h17_46 (chainextraP590k17h17_47))))))))))

private theorem chainextraP590k17h17_27 : ChainAt false policyextraP590k17h17 17 17 65556 0 46407 :=
  ChainAt.cons partextraP590k17h17_27 (ChainAt.cons partextraP590k17h17_28 (ChainAt.cons partextraP590k17h17_29 (chainextraP590k17h17_30)))

private theorem partextraP590k17h17_48 : entry false policyextraP590k17h17 17 17 72812 70127 5 992557 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_49 : entry false policyextraP590k17h17 17 17 70127 68297 5 968247 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_50 : entry false policyextraP590k17h17 17 17 68297 67034 5 951281 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_51 : entry false policyextraP590k17h17 17 17 67034 66122 5 939373 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_52 : entry false policyextraP590k17h17 17 17 66122 65482 5 930669 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_53 : entry false policyextraP590k17h17 17 17 65482 65068 5 924505 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_54 : entry false policyextraP590k17h17 17 17 65068 64729 5 920495 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_55 : entry false policyextraP590k17h17 17 17 64729 64441 5 917195 46407 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_57 : entry false policyextraP590k17h17 17 17 64441 62692 5 914383 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_58 : entry false policyextraP590k17h17 17 17 62692 61507 5 897085 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_59 : entry false policyextraP590k17h17 17 17 61507 60590 5 885149 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_60 : entry false policyextraP590k17h17 17 17 60590 59916 5 875789 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_61 : entry false policyextraP590k17h17 17 17 59916 59412 5 868835 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_62 : entry false policyextraP590k17h17 17 17 59412 58921 4 652771516364 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_63 : entry false policyextraP590k17h17 17 17 58921 58199 4 654849513302 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_64 : entry false policyextraP590k17h17 17 17 58199 57086 4 657911508742 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_65 : entry false policyextraP590k17h17 17 17 57086 55489 4 662641501570 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_66 : entry false policyextraP590k17h17 17 17 55489 53073 4 669449490958 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_67 : entry false policyextraP590k17h17 17 17 53073 49403 4 679793474122 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_68 : entry false policyextraP590k17h17 17 17 49403 43831 4 695619446502 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_69 : entry false policyextraP590k17h17 17 17 43831 35269 4 719909398664 46407 69610 = true := by
  decide +kernel

private theorem partextraP590k17h17_70 : entry false policyextraP590k17h17 17 17 35269 19048 4 545884 46407 69610 = true := by
  decide +kernel

private theorem chainextraP590k17h17_71 : ChainAt false policyextraP590k17h17 17 17 19048 46407 69610 :=
  ChainAt.close (by decide +kernel : min 69610 (Maple.exteriorCost 19048) < 46407)

private theorem chainextraP590k17h17_66 : ChainAt false policyextraP590k17h17 17 17 55489 46407 69610 :=
  ChainAt.cons partextraP590k17h17_66 (ChainAt.cons partextraP590k17h17_67 (ChainAt.cons partextraP590k17h17_68 (ChainAt.cons partextraP590k17h17_69 (ChainAt.cons partextraP590k17h17_70 (chainextraP590k17h17_71)))))

private theorem partextraP590k17h17_72 : entry false policyextraP590k17h17 17 17 64441 62062 5 845759 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_73 : entry false policyextraP590k17h17 17 17 62062 60328 5 818125 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_74 : entry false policyextraP590k17h17 17 17 60328 58864 5 797249 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_75 : entry false policyextraP590k17h17 17 17 58864 57784 5 779089 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_76 : entry false policyextraP590k17h17 17 17 57784 56941 5 765353 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_77 : entry false policyextraP590k17h17 17 17 56941 56312 5 754417 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_78 : entry false policyextraP590k17h17 17 17 56312 55815 5 746127 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_79 : entry false policyextraP590k17h17 17 17 55815 55149 4 580453319946 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_80 : entry false policyextraP590k17h17 17 17 55149 54176 4 583257313748 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_81 : entry false policyextraP590k17h17 17 17 54176 52616 4 587363304446 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_82 : entry false policyextraP590k17h17 17 17 52616 50280 4 593965288872 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_83 : entry false policyextraP590k17h17 17 17 50280 46547 4 659924 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_84 : entry false policyextraP590k17h17 17 17 46547 39526 4 598472 69610 92814 = true := by
  decide +kernel

private theorem partextraP590k17h17_85 : entry false policyextraP590k17h17 17 17 39526 25054 4 451308 69610 92814 = true := by
  decide +kernel

private theorem chainextraP590k17h17_86 : ChainAt false policyextraP590k17h17 17 17 25054 69610 92814 :=
  ChainAt.close (by decide +kernel : min 92814 (Maple.exteriorCost 25054) < 69610)

private theorem chainextraP590k17h17_81 : ChainAt false policyextraP590k17h17 17 17 54176 69610 92814 :=
  ChainAt.cons partextraP590k17h17_81 (ChainAt.cons partextraP590k17h17_82 (ChainAt.cons partextraP590k17h17_83 (ChainAt.cons partextraP590k17h17_84 (ChainAt.cons partextraP590k17h17_85 (chainextraP590k17h17_86)))))

private theorem chainextraP590k17h17_56 : ChainAt false policyextraP590k17h17 17 17 64441 46407 92814 :=
  ChainAt.split (mid:=69610) (ChainAt.cons partextraP590k17h17_57 (ChainAt.cons partextraP590k17h17_58 (ChainAt.cons partextraP590k17h17_59 (ChainAt.cons partextraP590k17h17_60 (ChainAt.cons partextraP590k17h17_61 (ChainAt.cons partextraP590k17h17_62 (ChainAt.cons partextraP590k17h17_63 (ChainAt.cons partextraP590k17h17_64 (ChainAt.cons partextraP590k17h17_65 (chainextraP590k17h17_66)))))))))) (ChainAt.cons partextraP590k17h17_72 (ChainAt.cons partextraP590k17h17_73 (ChainAt.cons partextraP590k17h17_74 (ChainAt.cons partextraP590k17h17_75 (ChainAt.cons partextraP590k17h17_76 (ChainAt.cons partextraP590k17h17_77 (ChainAt.cons partextraP590k17h17_78 (ChainAt.cons partextraP590k17h17_79 (ChainAt.cons partextraP590k17h17_80 (chainextraP590k17h17_81))))))))))

private theorem chainextraP590k17h17_52 : ChainAt false policyextraP590k17h17 17 17 66122 46407 92814 :=
  ChainAt.cons partextraP590k17h17_52 (ChainAt.cons partextraP590k17h17_53 (ChainAt.cons partextraP590k17h17_54 (ChainAt.cons partextraP590k17h17_55 (chainextraP590k17h17_56))))

private theorem chainextraP590k17h17_22 : ChainAt false policyextraP590k17h17 17 17 72812 0 92814 :=
  ChainAt.split (mid:=46407) (ChainAt.cons partextraP590k17h17_23 (ChainAt.cons partextraP590k17h17_24 (ChainAt.cons partextraP590k17h17_25 (ChainAt.cons partextraP590k17h17_26 (chainextraP590k17h17_27))))) (ChainAt.cons partextraP590k17h17_48 (ChainAt.cons partextraP590k17h17_49 (ChainAt.cons partextraP590k17h17_50 (ChainAt.cons partextraP590k17h17_51 (chainextraP590k17h17_52)))))

private theorem partextraP590k17h17_87 : entry false policyextraP590k17h17 17 17 84199 80392 4 989085 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_88 : entry false policyextraP590k17h17 17 17 80392 77136 5 950037 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_89 : entry false policyextraP590k17h17 17 17 77136 74188 5 914973 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_90 : entry false policyextraP590k17h17 17 17 74188 71602 5 881695 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_91 : entry false policyextraP590k17h17 17 17 71602 69070 5 851127 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_92 : entry false policyextraP590k17h17 17 17 69070 66790 5 819761 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_93 : entry false policyextraP590k17h17 17 17 66790 64492 5 790117 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_94 : entry false policyextraP590k17h17 17 17 64492 62198 5 758679 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_95 : entry false policyextraP590k17h17 17 17 62198 59981 5 725459 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_96 : entry false policyextraP590k17h17 17 17 59981 57507 5 691269 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_97 : entry false policyextraP590k17h17 17 17 57507 54950 5 650127 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_98 : entry false policyextraP590k17h17 17 17 54950 51990 5 603327 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_99 : entry false policyextraP590k17h17 17 17 51990 47616 4 541460 92814 1000000 = true := by
  decide +kernel

private theorem partextraP590k17h17_100 : entry false policyextraP590k17h17 17 17 47616 37200 4 528184949766 92814 1000000 = true := by
  decide +kernel

private theorem chainextraP590k17h17_101 : ChainAt false policyextraP590k17h17 17 17 37200 92814 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37200) < 92814)

private theorem chainextraP590k17h17_99 : ChainAt false policyextraP590k17h17 17 17 51990 92814 1000000 :=
  ChainAt.cons partextraP590k17h17_99 (ChainAt.cons partextraP590k17h17_100 (chainextraP590k17h17_101))

private theorem chainextraP590k17h17_14 : ChainAt false policyextraP590k17h17 17 17 84199 0 1000000 :=
  ChainAt.split (mid:=92814) (ChainAt.cons partextraP590k17h17_15 (ChainAt.cons partextraP590k17h17_16 (ChainAt.cons partextraP590k17h17_17 (ChainAt.cons partextraP590k17h17_18 (ChainAt.cons partextraP590k17h17_19 (ChainAt.cons partextraP590k17h17_20 (ChainAt.cons partextraP590k17h17_21 (chainextraP590k17h17_22)))))))) (ChainAt.cons partextraP590k17h17_87 (ChainAt.cons partextraP590k17h17_88 (ChainAt.cons partextraP590k17h17_89 (ChainAt.cons partextraP590k17h17_90 (ChainAt.cons partextraP590k17h17_91 (ChainAt.cons partextraP590k17h17_92 (ChainAt.cons partextraP590k17h17_93 (ChainAt.cons partextraP590k17h17_94 (ChainAt.cons partextraP590k17h17_95 (ChainAt.cons partextraP590k17h17_96 (ChainAt.cons partextraP590k17h17_97 (ChainAt.cons partextraP590k17h17_98 (chainextraP590k17h17_99)))))))))))))

private theorem chainextraP590k17h17_13 : ChainAt false policyextraP590k17h17 17 17 84474 0 1000000 :=
  ChainAt.cons partextraP590k17h17_13 (chainextraP590k17h17_14)

private theorem coverextraP590k17h17 : Covers false policyextraP590k17h17 17 17 :=
  ChainAt.cons partextraP590k17h17_0 (ChainAt.cons partextraP590k17h17_1 (ChainAt.cons partextraP590k17h17_2 (ChainAt.cons partextraP590k17h17_3 (ChainAt.cons partextraP590k17h17_4 (ChainAt.cons partextraP590k17h17_5 (ChainAt.cons partextraP590k17h17_6 (ChainAt.cons partextraP590k17h17_7 (ChainAt.cons partextraP590k17h17_8 (ChainAt.cons partextraP590k17h17_9 (ChainAt.cons partextraP590k17h17_10 (ChainAt.cons partextraP590k17h17_11 (ChainAt.cons partextraP590k17h17_12 (chainextraP590k17h17_13)))))))))))))

theorem rangeextraP590k17h17 : Section false 590 603 17 17 :=
  section_of (k:=17) (H:=17) (N:=590) (M:=603) (p:=10044) (u:=98332) (P:=34946) coverextraP590k17h17 tollextraP590k17h17 gainextraP590k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
