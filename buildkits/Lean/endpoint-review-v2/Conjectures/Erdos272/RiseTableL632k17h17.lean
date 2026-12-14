module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 632 to 635, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL632k17h17 : Mid.Policy := ⟨632, 635, 8, 5, 9723, 101348, false⟩

private theorem gainL632k17h17 : WorstPoint.Gram.checkGain true 16 40434 632 4 = true := by
  decide +kernel

private theorem tollL632k17h17 : WorstPoint.hitToll policyL632k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL632k17h17_0 : entry false policyL632k17h17 17 17 254000 147670 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_1 : entry false policyL632k17h17 17 17 147670 126357 4 1540317 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_2 : entry false policyL632k17h17 17 17 126357 114776 4 1425071 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_3 : entry false policyL632k17h17 17 17 114776 101097 4 1358347 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_4 : entry false policyL632k17h17 17 17 101097 91937 4 1275033 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_5 : entry false policyL632k17h17 17 17 91937 85925 4 1216047 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_6 : entry false policyL632k17h17 17 17 85925 82047 4 1175721 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_7 : entry false policyL632k17h17 17 17 82047 79526 4 1148955 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_8 : entry false policyL632k17h17 17 17 79526 77604 4 1131217 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_9 : entry false policyL632k17h17 17 17 77604 76354 4 1117501 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_10 : entry false policyL632k17h17 17 17 76354 75598 4 1108491 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_11 : entry false policyL632k17h17 17 17 75598 75142 4 1103005 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_12 : entry false policyL632k17h17 17 17 75142 74826 4 1099683 0 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_14 : entry false policyL632k17h17 17 17 74826 70276 4 1097375 0 81462 = true := by
  decide +kernel

private theorem partL632k17h17_15 : entry false policyL632k17h17 17 17 70276 67923 4 1063587 0 81462 = true := by
  decide +kernel

private theorem partL632k17h17_16 : entry false policyL632k17h17 17 17 67923 66651 4 1045683 0 81462 = true := by
  decide +kernel

private theorem partL632k17h17_17 : entry false policyL632k17h17 17 17 66651 66010 4 1035877 0 81462 = true := by
  decide +kernel

private theorem partL632k17h17_18 : entry false policyL632k17h17 17 17 66010 65713 4 1030899 0 81462 = true := by
  decide +kernel

private theorem partL632k17h17_20 : entry false policyL632k17h17 17 17 65713 63269 4 1028583 0 40731 = true := by
  decide +kernel

private theorem partL632k17h17_21 : entry false policyL632k17h17 17 17 63269 61998 4 1009335 0 40731 = true := by
  decide +kernel

private theorem partL632k17h17_22 : entry false policyL632k17h17 17 17 61998 61313 4 999177 0 40731 = true := by
  decide +kernel

private theorem partL632k17h17_23 : entry false policyL632k17h17 17 17 61313 60952 4 993661 0 40731 = true := by
  decide +kernel

private theorem partL632k17h17_25 : entry false policyL632k17h17 17 17 60952 59497 4 990741 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_26 : entry false policyL632k17h17 17 17 59497 58494 5 978883 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_27 : entry false policyL632k17h17 17 17 58494 57750 5 970623 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_28 : entry false policyL632k17h17 17 17 57750 57193 5 964451 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_29 : entry false policyL632k17h17 17 17 57193 56790 5 959805 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_30 : entry false policyL632k17h17 17 17 56790 56485 5 956429 0 20365 = true := by
  decide +kernel

private theorem partL632k17h17_32 : entry false policyL632k17h17 17 17 56485 55530 5 953865 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_33 : entry false policyL632k17h17 17 17 55530 54823 5 945795 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_34 : entry false policyL632k17h17 17 17 54823 54327 4 939774 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_35 : entry false policyL632k17h17 17 17 54327 53410 4 935528 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_36 : entry false policyL632k17h17 17 17 53410 51655 4 927626 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_37 : entry false policyL632k17h17 17 17 51655 48390 4 912310 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_38 : entry false policyL632k17h17 17 17 48390 42319 4 883110 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_39 : entry false policyL632k17h17 17 17 42319 30725 4 826064 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_40 : entry false policyL632k17h17 17 17 30725 7872 4 704342 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_41 : entry false policyL632k17h17 17 17 7872 0 2 358098 0 10182 = true := by
  decide +kernel

private theorem partL632k17h17_42 : entry false policyL632k17h17 17 17 56485 55449 5 930605 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_43 : entry false policyL632k17h17 17 17 55449 54683 5 921421 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_44 : entry false policyL632k17h17 17 17 54683 53759 4 914568 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_45 : entry false policyL632k17h17 17 17 53759 52015 4 906232 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_46 : entry false policyL632k17h17 17 17 52015 48740 4 890282 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_47 : entry false policyL632k17h17 17 17 48740 42644 4 859506 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_48 : entry false policyL632k17h17 17 17 42644 31040 4 798976 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_49 : entry false policyL632k17h17 17 17 31040 8105 4 668234 10182 20365 = true := by
  decide +kernel

private theorem partL632k17h17_50 : entry false policyL632k17h17 17 17 8105 0 2 244106 10182 20365 = true := by
  decide +kernel

private theorem chainL632k17h17_31 : ChainAt false policyL632k17h17 17 17 56485 0 20365 :=
  ChainAt.split (mid:=10182) (ChainAt.cons partL632k17h17_32 (ChainAt.cons partL632k17h17_33 (ChainAt.cons partL632k17h17_34 (ChainAt.cons partL632k17h17_35 (ChainAt.cons partL632k17h17_36 (ChainAt.cons partL632k17h17_37 (ChainAt.cons partL632k17h17_38 (ChainAt.cons partL632k17h17_39 (ChainAt.cons partL632k17h17_40 (ChainAt.endAt partL632k17h17_41)))))))))) (ChainAt.cons partL632k17h17_42 (ChainAt.cons partL632k17h17_43 (ChainAt.cons partL632k17h17_44 (ChainAt.cons partL632k17h17_45 (ChainAt.cons partL632k17h17_46 (ChainAt.cons partL632k17h17_47 (ChainAt.cons partL632k17h17_48 (ChainAt.cons partL632k17h17_49 (ChainAt.endAt partL632k17h17_50)))))))))

private theorem chainL632k17h17_27 : ChainAt false policyL632k17h17 17 17 58494 0 20365 :=
  ChainAt.cons partL632k17h17_27 (ChainAt.cons partL632k17h17_28 (ChainAt.cons partL632k17h17_29 (ChainAt.cons partL632k17h17_30 (chainL632k17h17_31))))

private theorem partL632k17h17_51 : entry false policyL632k17h17 17 17 60952 59451 5 946135 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_52 : entry false policyL632k17h17 17 17 59451 58343 5 932727 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_53 : entry false policyL632k17h17 17 17 58343 57478 5 922697 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_54 : entry false policyL632k17h17 17 17 57478 56833 5 914787 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_55 : entry false policyL632k17h17 17 17 56833 56318 5 908841 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_56 : entry false policyL632k17h17 17 17 56318 55965 5 904063 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_57 : entry false policyL632k17h17 17 17 55965 55659 5 900775 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_58 : entry false policyL632k17h17 17 17 55659 55427 5 897913 20365 40731 = true := by
  decide +kernel

private theorem partL632k17h17_60 : entry false policyL632k17h17 17 17 55427 54450 5 895737 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_61 : entry false policyL632k17h17 17 17 54450 52947 4 886510 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_62 : entry false policyL632k17h17 17 17 52947 50122 4 872116 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_63 : entry false policyL632k17h17 17 17 50122 44849 4 844362 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_64 : entry false policyL632k17h17 17 17 44849 34851 4 789802 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_65 : entry false policyL632k17h17 17 17 34851 15288 4 673498 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_66 : entry false policyL632k17h17 17 17 15288 0 2 332630 20365 30548 = true := by
  decide +kernel

private theorem partL632k17h17_67 : entry false policyL632k17h17 17 17 55427 54127 5 868151 30548 40731 = true := by
  decide +kernel

private theorem partL632k17h17_68 : entry false policyL632k17h17 17 17 54127 51902 4 855108 30548 40731 = true := by
  decide +kernel

private theorem partL632k17h17_69 : entry false policyL632k17h17 17 17 51902 47673 4 832268 30548 40731 = true := by
  decide +kernel

private theorem partL632k17h17_70 : entry false policyL632k17h17 17 17 47673 39727 4 786874 30548 40731 = true := by
  decide +kernel

private theorem partL632k17h17_71 : entry false policyL632k17h17 17 17 39727 24425 4 692772 30548 40731 = true := by
  decide +kernel

private theorem partL632k17h17_72 : entry false policyL632k17h17 17 17 24425 0 3 451788 30548 40731 = true := by
  decide +kernel

private theorem chainL632k17h17_59 : ChainAt false policyL632k17h17 17 17 55427 20365 40731 :=
  ChainAt.split (mid:=30548) (ChainAt.cons partL632k17h17_60 (ChainAt.cons partL632k17h17_61 (ChainAt.cons partL632k17h17_62 (ChainAt.cons partL632k17h17_63 (ChainAt.cons partL632k17h17_64 (ChainAt.cons partL632k17h17_65 (ChainAt.endAt partL632k17h17_66))))))) (ChainAt.cons partL632k17h17_67 (ChainAt.cons partL632k17h17_68 (ChainAt.cons partL632k17h17_69 (ChainAt.cons partL632k17h17_70 (ChainAt.cons partL632k17h17_71 (ChainAt.endAt partL632k17h17_72))))))

private theorem chainL632k17h17_53 : ChainAt false policyL632k17h17 17 17 58343 20365 40731 :=
  ChainAt.cons partL632k17h17_53 (ChainAt.cons partL632k17h17_54 (ChainAt.cons partL632k17h17_55 (ChainAt.cons partL632k17h17_56 (ChainAt.cons partL632k17h17_57 (ChainAt.cons partL632k17h17_58 (chainL632k17h17_59))))))

private theorem chainL632k17h17_24 : ChainAt false policyL632k17h17 17 17 60952 0 40731 :=
  ChainAt.split (mid:=20365) (ChainAt.cons partL632k17h17_25 (ChainAt.cons partL632k17h17_26 (chainL632k17h17_27))) (ChainAt.cons partL632k17h17_51 (ChainAt.cons partL632k17h17_52 (chainL632k17h17_53)))

private theorem partL632k17h17_73 : entry false policyL632k17h17 17 17 65713 63688 4 940349 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_74 : entry false policyL632k17h17 17 17 63688 62541 4 921203 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_75 : entry false policyL632k17h17 17 17 62541 61725 5 910161 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_76 : entry false policyL632k17h17 17 17 61725 61083 5 902215 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_77 : entry false policyL632k17h17 17 17 61083 60623 5 895907 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_78 : entry false policyL632k17h17 17 17 60623 60264 5 891359 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_79 : entry false policyL632k17h17 17 17 60264 60019 5 887791 40731 81462 = true := by
  decide +kernel

private theorem partL632k17h17_81 : entry false policyL632k17h17 17 17 60019 58310 5 885347 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_82 : entry false policyL632k17h17 17 17 58310 56834 5 868085 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_83 : entry false policyL632k17h17 17 17 56834 55702 5 852865 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_84 : entry false policyL632k17h17 17 17 55702 54809 5 840985 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_85 : entry false policyL632k17h17 17 17 54809 53349 4 831478 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_86 : entry false policyL632k17h17 17 17 53349 50581 4 815670 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_87 : entry false policyL632k17h17 17 17 50581 45370 4 784724 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_88 : entry false policyL632k17h17 17 17 45370 35428 4 722400 40731 61096 = true := by
  decide +kernel

private theorem partL632k17h17_89 : entry false policyL632k17h17 17 17 35428 15607 4 582294 40731 61096 = true := by
  decide +kernel

private theorem chainL632k17h17_90 : ChainAt false policyL632k17h17 17 17 15607 40731 61096 :=
  ChainAt.close (by decide +kernel : min 61096 (Maple.exteriorCost 15607) < 40731)

private theorem partL632k17h17_91 : entry false policyL632k17h17 17 17 60019 57350 5 822865 61096 81462 = true := by
  decide +kernel

private theorem partL632k17h17_92 : entry false policyL632k17h17 17 17 57350 54935 5 791549 61096 81462 = true := by
  decide +kernel

private theorem partL632k17h17_93 : entry false policyL632k17h17 17 17 54935 52370 4 761886 61096 81462 = true := by
  decide +kernel

private theorem partL632k17h17_94 : entry false policyL632k17h17 17 17 52370 47425 4 728786 61096 81462 = true := by
  decide +kernel

private theorem partL632k17h17_95 : entry false policyL632k17h17 17 17 47425 37797 4 659212 61096 81462 = true := by
  decide +kernel

private theorem partL632k17h17_96 : entry false policyL632k17h17 17 17 37797 17985 4 487214 61096 81462 = true := by
  decide +kernel

private theorem chainL632k17h17_97 : ChainAt false policyL632k17h17 17 17 17985 61096 81462 :=
  ChainAt.close (by decide +kernel : min 81462 (Maple.exteriorCost 17985) < 61096)

private theorem chainL632k17h17_80 : ChainAt false policyL632k17h17 17 17 60019 40731 81462 :=
  ChainAt.split (mid:=61096) (ChainAt.cons partL632k17h17_81 (ChainAt.cons partL632k17h17_82 (ChainAt.cons partL632k17h17_83 (ChainAt.cons partL632k17h17_84 (ChainAt.cons partL632k17h17_85 (ChainAt.cons partL632k17h17_86 (ChainAt.cons partL632k17h17_87 (ChainAt.cons partL632k17h17_88 (ChainAt.cons partL632k17h17_89 (chainL632k17h17_90)))))))))) (ChainAt.cons partL632k17h17_91 (ChainAt.cons partL632k17h17_92 (ChainAt.cons partL632k17h17_93 (ChainAt.cons partL632k17h17_94 (ChainAt.cons partL632k17h17_95 (ChainAt.cons partL632k17h17_96 (chainL632k17h17_97)))))))

private theorem chainL632k17h17_19 : ChainAt false policyL632k17h17 17 17 65713 0 81462 :=
  ChainAt.split (mid:=40731) (ChainAt.cons partL632k17h17_20 (ChainAt.cons partL632k17h17_21 (ChainAt.cons partL632k17h17_22 (ChainAt.cons partL632k17h17_23 (chainL632k17h17_24))))) (ChainAt.cons partL632k17h17_73 (ChainAt.cons partL632k17h17_74 (ChainAt.cons partL632k17h17_75 (ChainAt.cons partL632k17h17_76 (ChainAt.cons partL632k17h17_77 (ChainAt.cons partL632k17h17_78 (ChainAt.cons partL632k17h17_79 (chainL632k17h17_80))))))))

private theorem partL632k17h17_98 : entry false policyL632k17h17 17 17 74826 70684 4 922475 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_99 : entry false policyL632k17h17 17 17 70684 67696 4 877317 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_100 : entry false policyL632k17h17 17 17 67696 65375 5 842871 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_101 : entry false policyL632k17h17 17 17 65375 62831 5 814855 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_102 : entry false policyL632k17h17 17 17 62831 60249 5 782685 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_103 : entry false policyL632k17h17 17 17 60249 57546 5 748219 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_104 : entry false policyL632k17h17 17 17 57546 54400 5 709803 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_105 : entry false policyL632k17h17 17 17 54400 50251 4 661350 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_106 : entry false policyL632k17h17 17 17 50251 41385 4 589048 81462 1000000 = true := by
  decide +kernel

private theorem partL632k17h17_107 : entry false policyL632k17h17 17 17 41385 20950 4 358500 81462 1000000 = true := by
  decide +kernel

private theorem chainL632k17h17_108 : ChainAt false policyL632k17h17 17 17 20950 81462 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20950) < 81462)

private theorem chainL632k17h17_13 : ChainAt false policyL632k17h17 17 17 74826 0 1000000 :=
  ChainAt.split (mid:=81462) (ChainAt.cons partL632k17h17_14 (ChainAt.cons partL632k17h17_15 (ChainAt.cons partL632k17h17_16 (ChainAt.cons partL632k17h17_17 (ChainAt.cons partL632k17h17_18 (chainL632k17h17_19)))))) (ChainAt.cons partL632k17h17_98 (ChainAt.cons partL632k17h17_99 (ChainAt.cons partL632k17h17_100 (ChainAt.cons partL632k17h17_101 (ChainAt.cons partL632k17h17_102 (ChainAt.cons partL632k17h17_103 (ChainAt.cons partL632k17h17_104 (ChainAt.cons partL632k17h17_105 (ChainAt.cons partL632k17h17_106 (ChainAt.cons partL632k17h17_107 (chainL632k17h17_108)))))))))))

private theorem coverL632k17h17 : Covers false policyL632k17h17 17 17 :=
  ChainAt.cons partL632k17h17_0 (ChainAt.cons partL632k17h17_1 (ChainAt.cons partL632k17h17_2 (ChainAt.cons partL632k17h17_3 (ChainAt.cons partL632k17h17_4 (ChainAt.cons partL632k17h17_5 (ChainAt.cons partL632k17h17_6 (ChainAt.cons partL632k17h17_7 (ChainAt.cons partL632k17h17_8 (ChainAt.cons partL632k17h17_9 (ChainAt.cons partL632k17h17_10 (ChainAt.cons partL632k17h17_11 (ChainAt.cons partL632k17h17_12 (chainL632k17h17_13)))))))))))))

theorem rangeL632k17h17 : Section 632 635 17 17 :=
  section_of (p:=9723) (u:=101348) (P:=40434) coverL632k17h17 tollL632k17h17 gainL632k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
