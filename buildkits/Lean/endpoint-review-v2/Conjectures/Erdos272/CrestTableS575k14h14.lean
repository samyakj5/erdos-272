module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k14h14 : Mid.Policy := ⟨575, 631, 8, 5, 10140, 97211, false⟩

private theorem gainS575k14h14 : WorstPoint.Gram.checkGain true 14 33499 575 57 = true := by
  decide +kernel

private theorem tollS575k14h14 : WorstPoint.crestToll policyS575k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k14h14_0 : entry true policyS575k14h14 14 14 254000 154468 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_1 : entry true policyS575k14h14 14 14 154468 129108 3 1575609 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_2 : entry true policyS575k14h14 14 14 129108 115474 3 1440777 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_3 : entry true policyS575k14h14 14 14 115474 100788 3 1362771 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_4 : entry true policyS575k14h14 14 14 100788 90934 3 1273397 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_5 : entry true policyS575k14h14 14 14 90934 84647 3 1209723 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_6 : entry true policyS575k14h14 14 14 84647 80193 4 1167279 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_7 : entry true policyS575k14h14 14 14 80193 76656 4 1136247 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_8 : entry true policyS575k14h14 14 14 76656 73606 4 1110985 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_9 : entry true policyS575k14h14 14 14 73606 71129 4 1088729 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_10 : entry true policyS575k14h14 14 14 71129 68823 4 1070313 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_11 : entry true policyS575k14h14 14 14 68823 66897 4 1052877 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_12 : entry true policyS575k14h14 14 14 66897 65412 4 1038091 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_13 : entry true policyS575k14h14 14 14 65412 63946 4 1026543 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_14 : entry true policyS575k14h14 14 14 63946 62732 4 1015013 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_15 : entry true policyS575k14h14 14 14 62732 61725 4 1005367 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_16 : entry true policyS575k14h14 14 14 61725 60861 4 997293 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_17 : entry true policyS575k14h14 14 14 60861 60197 4 990313 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_18 : entry true policyS575k14h14 14 14 60197 59617 4 984915 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_19 : entry true policyS575k14h14 14 14 59617 59124 4 980175 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_20 : entry true policyS575k14h14 14 14 59124 58687 4 976129 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_21 : entry true policyS575k14h14 14 14 58687 58346 4 972527 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_22 : entry true policyS575k14h14 14 14 58346 58017 4 969709 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_23 : entry true policyS575k14h14 14 14 58017 57755 4 966981 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_24 : entry true policyS575k14h14 14 14 57755 57472 4 964803 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_25 : entry true policyS575k14h14 14 14 57472 57248 4 962445 0 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_27 : entry true policyS575k14h14 14 14 57248 52911 4 960575 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_28 : entry true policyS575k14h14 14 14 52911 49903 4 923607 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_29 : entry true policyS575k14h14 14 14 49903 47936 4 897071 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_30 : entry true policyS575k14h14 14 14 47936 46428 4 879283 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_31 : entry true policyS575k14h14 14 14 46428 45341 4 865399 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_32 : entry true policyS575k14h14 14 14 45341 44614 4 855249 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_33 : entry true policyS575k14h14 14 14 44614 44020 4 848393 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_34 : entry true policyS575k14h14 14 14 44020 43601 4 842749 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_35 : entry true policyS575k14h14 14 14 43601 43302 4 838747 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_36 : entry true policyS575k14h14 14 14 43302 43081 4 835877 0 60965 = true := by
  decide +kernel

private theorem partS575k14h14_38 : entry true policyS575k14h14 14 14 43081 40808 4 833751 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_39 : entry true policyS575k14h14 14 14 40808 39134 4 811551 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_40 : entry true policyS575k14h14 14 14 39134 37850 4 794805 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_41 : entry true policyS575k14h14 14 14 37850 36894 4 781715 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_42 : entry true policyS575k14h14 14 14 36894 36213 4 771825 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_43 : entry true policyS575k14h14 14 14 36213 35607 4 764701 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_44 : entry true policyS575k14h14 14 14 35607 35130 4 758305 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_45 : entry true policyS575k14h14 14 14 35130 34798 4 753231 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_46 : entry true policyS575k14h14 14 14 34798 34565 4 749681 0 30482 = true := by
  decide +kernel

private theorem partS575k14h14_48 : entry true policyS575k14h14 14 14 34565 33356 4 747179 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_49 : entry true policyS575k14h14 14 14 33356 32438 4 734057 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_50 : entry true policyS575k14h14 14 14 32438 31767 4 723935 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_51 : entry true policyS575k14h14 14 14 31767 31236 4 716443 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_52 : entry true policyS575k14h14 14 14 31236 30844 4 710461 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_53 : entry true policyS575k14h14 14 14 30844 30569 4 706011 0 15241 = true := by
  decide +kernel

private theorem partS575k14h14_55 : entry true policyS575k14h14 14 14 30569 29880 4 702871 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_56 : entry true policyS575k14h14 14 14 29880 29351 4 694945 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_57 : entry true policyS575k14h14 14 14 29351 28932 4 688797 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_58 : entry true policyS575k14h14 14 14 28932 28138 4 966771650658 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_59 : entry true policyS575k14h14 14 14 28138 26438 4 970513644998 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_60 : entry true policyS575k14h14 14 14 26438 22608 3 1027307681208 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_61 : entry true policyS575k14h14 14 14 22608 13556 3 1046105651054 0 7620 = true := by
  decide +kernel

private theorem partS575k14h14_62 : entry true policyS575k14h14 14 14 13556 0 3 1091425560656 0 7620 = true := by
  decide +kernel

private theorem chainS575k14h14_55 : ChainAt true policyS575k14h14 14 14 30569 0 7620 :=
  ChainAt.cons partS575k14h14_55 (ChainAt.cons partS575k14h14_56 (ChainAt.cons partS575k14h14_57 (ChainAt.cons partS575k14h14_58 (ChainAt.cons partS575k14h14_59 (ChainAt.cons partS575k14h14_60 (ChainAt.cons partS575k14h14_61 (ChainAt.endAt partS575k14h14_62)))))))

private theorem partS575k14h14_63 : entry true policyS575k14h14 14 14 30569 29649 4 673257 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_64 : entry true policyS575k14h14 14 14 29649 28960 4 661913 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_65 : entry true policyS575k14h14 14 14 28960 27819 4 936429589712 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_66 : entry true policyS575k14h14 14 14 27819 25328 3 990049628780 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_67 : entry true policyS575k14h14 14 14 25328 19470 3 1002123607832 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_68 : entry true policyS575k14h14 14 14 19470 5360 3 1030877550418 7620 15241 = true := by
  decide +kernel

private theorem partS575k14h14_69 : entry true policyS575k14h14 14 14 5360 0 2 176966 7620 15241 = true := by
  decide +kernel

private theorem chainS575k14h14_63 : ChainAt true policyS575k14h14 14 14 30569 7620 15241 :=
  ChainAt.cons partS575k14h14_63 (ChainAt.cons partS575k14h14_64 (ChainAt.cons partS575k14h14_65 (ChainAt.cons partS575k14h14_66 (ChainAt.cons partS575k14h14_67 (ChainAt.cons partS575k14h14_68 (ChainAt.endAt partS575k14h14_69))))))

private theorem chainS575k14h14_54 : ChainAt true policyS575k14h14 14 14 30569 0 15241 :=
  ChainAt.split (mid:=7620) (chainS575k14h14_55) (chainS575k14h14_63)

private theorem partS575k14h14_70 : entry true policyS575k14h14 14 14 34565 32995 4 691293 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_71 : entry true policyS575k14h14 14 14 32995 31770 4 671897 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_72 : entry true policyS575k14h14 14 14 31770 30808 4 656345 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_73 : entry true policyS575k14h14 14 14 30808 30062 4 643853 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_74 : entry true policyS575k14h14 14 14 30062 29472 4 633989 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_75 : entry true policyS575k14h14 14 14 29472 29021 4 626069 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_76 : entry true policyS575k14h14 14 14 29021 28662 4 619943 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_77 : entry true policyS575k14h14 14 14 28662 28374 4 615021 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_78 : entry true policyS575k14h14 14 14 28374 28146 4 611043 15241 30482 = true := by
  decide +kernel

private theorem partS575k14h14_80 : entry true policyS575k14h14 14 14 28146 25558 4 910133518004 15241 22861 = true := by
  decide +kernel

private theorem partS575k14h14_81 : entry true policyS575k14h14 14 14 25558 19489 3 970539541122 15241 22861 = true := by
  decide +kernel

private theorem partS575k14h14_82 : entry true policyS575k14h14 14 14 19489 4739 3 1000131470958 15241 22861 = true := by
  decide +kernel

private theorem chainS575k14h14_83 : ChainAt true policyS575k14h14 14 14 4739 15241 22861 :=
  ChainAt.close (by decide +kernel : min 22861 (Maple.exteriorCost 4739) < 15241)

private theorem partS575k14h14_84 : entry true policyS575k14h14 14 14 28146 24955 4 880159448562 22861 30482 = true := by
  decide +kernel

private theorem partS575k14h14_85 : entry true policyS575k14h14 14 14 24955 17498 3 943113459766 22861 30482 = true := by
  decide +kernel

private theorem partS575k14h14_86 : entry true policyS575k14h14 14 14 17498 0 3 364146 22861 30482 = true := by
  decide +kernel

private theorem chainS575k14h14_79 : ChainAt true policyS575k14h14 14 14 28146 15241 30482 :=
  ChainAt.split (mid:=22861) (ChainAt.cons partS575k14h14_80 (ChainAt.cons partS575k14h14_81 (ChainAt.cons partS575k14h14_82 (chainS575k14h14_83)))) (ChainAt.cons partS575k14h14_84 (ChainAt.cons partS575k14h14_85 (ChainAt.endAt partS575k14h14_86)))

private theorem chainS575k14h14_77 : ChainAt true policyS575k14h14 14 14 28662 15241 30482 :=
  ChainAt.cons partS575k14h14_77 (ChainAt.cons partS575k14h14_78 (chainS575k14h14_79))

private theorem chainS575k14h14_47 : ChainAt true policyS575k14h14 14 14 34565 0 30482 :=
  ChainAt.split (mid:=15241) (ChainAt.cons partS575k14h14_48 (ChainAt.cons partS575k14h14_49 (ChainAt.cons partS575k14h14_50 (ChainAt.cons partS575k14h14_51 (ChainAt.cons partS575k14h14_52 (ChainAt.cons partS575k14h14_53 (chainS575k14h14_54))))))) (ChainAt.cons partS575k14h14_70 (ChainAt.cons partS575k14h14_71 (ChainAt.cons partS575k14h14_72 (ChainAt.cons partS575k14h14_73 (ChainAt.cons partS575k14h14_74 (ChainAt.cons partS575k14h14_75 (ChainAt.cons partS575k14h14_76 (chainS575k14h14_77))))))))

private theorem chainS575k14h14_41 : ChainAt true policyS575k14h14 14 14 37850 0 30482 :=
  ChainAt.cons partS575k14h14_41 (ChainAt.cons partS575k14h14_42 (ChainAt.cons partS575k14h14_43 (ChainAt.cons partS575k14h14_44 (ChainAt.cons partS575k14h14_45 (ChainAt.cons partS575k14h14_46 (chainS575k14h14_47))))))

private theorem partS575k14h14_87 : entry true policyS575k14h14 14 14 43081 40285 4 734667 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_88 : entry true policyS575k14h14 14 14 40285 37991 4 700417 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_89 : entry true policyS575k14h14 14 14 37991 36209 4 670873 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_90 : entry true policyS575k14h14 14 14 36209 34646 4 646889 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_91 : entry true policyS575k14h14 14 14 34646 33387 4 625009 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_92 : entry true policyS575k14h14 14 14 33387 32301 4 606743 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_93 : entry true policyS575k14h14 14 14 32301 31379 4 590477 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_94 : entry true policyS575k14h14 14 14 31379 30597 4 576261 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_95 : entry true policyS575k14h14 14 14 30597 29949 4 563889 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_96 : entry true policyS575k14h14 14 14 29949 29392 4 553397 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_97 : entry true policyS575k14h14 14 14 29392 28913 4 544197 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_98 : entry true policyS575k14h14 14 14 28913 28376 4 536141 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_99 : entry true policyS575k14h14 14 14 28376 27842 4 526943 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_100 : entry true policyS575k14h14 14 14 27842 27269 4 517613 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_101 : entry true policyS575k14h14 14 14 27269 26168 4 507380 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_102 : entry true policyS575k14h14 14 14 26168 23040 4 487026 30482 60965 = true := by
  decide +kernel

private theorem partS575k14h14_103 : entry true policyS575k14h14 14 14 23040 13627 3 422944 30482 60965 = true := by
  decide +kernel

private theorem chainS575k14h14_104 : ChainAt true policyS575k14h14 14 14 13627 30482 60965 :=
  ChainAt.close (by decide +kernel : min 60965 (Maple.exteriorCost 13627) < 30482)

private theorem chainS575k14h14_90 : ChainAt true policyS575k14h14 14 14 36209 30482 60965 :=
  ChainAt.cons partS575k14h14_90 (ChainAt.cons partS575k14h14_91 (ChainAt.cons partS575k14h14_92 (ChainAt.cons partS575k14h14_93 (ChainAt.cons partS575k14h14_94 (ChainAt.cons partS575k14h14_95 (ChainAt.cons partS575k14h14_96 (ChainAt.cons partS575k14h14_97 (ChainAt.cons partS575k14h14_98 (ChainAt.cons partS575k14h14_99 (ChainAt.cons partS575k14h14_100 (ChainAt.cons partS575k14h14_101 (ChainAt.cons partS575k14h14_102 (ChainAt.cons partS575k14h14_103 (chainS575k14h14_104))))))))))))))

private theorem chainS575k14h14_37 : ChainAt true policyS575k14h14 14 14 43081 0 60965 :=
  ChainAt.split (mid:=30482) (ChainAt.cons partS575k14h14_38 (ChainAt.cons partS575k14h14_39 (ChainAt.cons partS575k14h14_40 (chainS575k14h14_41)))) (ChainAt.cons partS575k14h14_87 (ChainAt.cons partS575k14h14_88 (ChainAt.cons partS575k14h14_89 (chainS575k14h14_90))))

private theorem chainS575k14h14_27 : ChainAt true policyS575k14h14 14 14 57248 0 60965 :=
  ChainAt.cons partS575k14h14_27 (ChainAt.cons partS575k14h14_28 (ChainAt.cons partS575k14h14_29 (ChainAt.cons partS575k14h14_30 (ChainAt.cons partS575k14h14_31 (ChainAt.cons partS575k14h14_32 (ChainAt.cons partS575k14h14_33 (ChainAt.cons partS575k14h14_34 (ChainAt.cons partS575k14h14_35 (ChainAt.cons partS575k14h14_36 (chainS575k14h14_37))))))))))

private theorem partS575k14h14_105 : entry true policyS575k14h14 14 14 57248 52166 4 791111 60965 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_106 : entry true policyS575k14h14 14 14 52166 47208 4 726943 60965 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_107 : entry true policyS575k14h14 14 14 47208 42162 4 656925 60965 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_108 : entry true policyS575k14h14 14 14 42162 36705 4 574595 60965 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_109 : entry true policyS575k14h14 14 14 36705 30119 4 463713 60965 1000000 = true := by
  decide +kernel

private theorem partS575k14h14_110 : entry true policyS575k14h14 14 14 30119 16755 5 220579 60965 1000000 = true := by
  decide +kernel

private theorem chainS575k14h14_111 : ChainAt true policyS575k14h14 14 14 16755 60965 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16755) < 60965)

private theorem chainS575k14h14_105 : ChainAt true policyS575k14h14 14 14 57248 60965 1000000 :=
  ChainAt.cons partS575k14h14_105 (ChainAt.cons partS575k14h14_106 (ChainAt.cons partS575k14h14_107 (ChainAt.cons partS575k14h14_108 (ChainAt.cons partS575k14h14_109 (ChainAt.cons partS575k14h14_110 (chainS575k14h14_111))))))

private theorem chainS575k14h14_26 : ChainAt true policyS575k14h14 14 14 57248 0 1000000 :=
  ChainAt.split (mid:=60965) (chainS575k14h14_27) (chainS575k14h14_105)

private theorem chainS575k14h14_13 : ChainAt true policyS575k14h14 14 14 65412 0 1000000 :=
  ChainAt.cons partS575k14h14_13 (ChainAt.cons partS575k14h14_14 (ChainAt.cons partS575k14h14_15 (ChainAt.cons partS575k14h14_16 (ChainAt.cons partS575k14h14_17 (ChainAt.cons partS575k14h14_18 (ChainAt.cons partS575k14h14_19 (ChainAt.cons partS575k14h14_20 (ChainAt.cons partS575k14h14_21 (ChainAt.cons partS575k14h14_22 (ChainAt.cons partS575k14h14_23 (ChainAt.cons partS575k14h14_24 (ChainAt.cons partS575k14h14_25 (chainS575k14h14_26)))))))))))))

private theorem coverS575k14h14 : Covers true policyS575k14h14 14 14 :=
  ChainAt.cons partS575k14h14_0 (ChainAt.cons partS575k14h14_1 (ChainAt.cons partS575k14h14_2 (ChainAt.cons partS575k14h14_3 (ChainAt.cons partS575k14h14_4 (ChainAt.cons partS575k14h14_5 (ChainAt.cons partS575k14h14_6 (ChainAt.cons partS575k14h14_7 (ChainAt.cons partS575k14h14_8 (ChainAt.cons partS575k14h14_9 (ChainAt.cons partS575k14h14_10 (ChainAt.cons partS575k14h14_11 (ChainAt.cons partS575k14h14_12 (chainS575k14h14_13)))))))))))))

theorem rangeS575k14h14 : Section true 575 631 14 14 :=
  section_of (p:=10140) (u:=97211) (P:=33499) coverS575k14h14 tollS575k14h14 gainS575k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
