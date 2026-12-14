module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL647k17h17 : Mid.Policy := ⟨647, 660, 7, 4, 9540, 100700, false⟩

private theorem gainextraL647k17h17 : WorstPoint.Gram.checkGain true 16 40260 647 14 = true := by
  decide +kernel

private theorem tollextraL647k17h17 : WorstPoint.hitToll policyextraL647k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL647k17h17_0 : entry false policyextraL647k17h17 17 17 254000 148238 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_1 : entry false policyextraL647k17h17 17 17 148238 126415 4 1543269 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_2 : entry false policyextraL647k17h17 17 17 126415 114691 4 1425397 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_3 : entry false policyextraL647k17h17 17 17 114691 100806 4 1357845 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_4 : entry false policyextraL647k17h17 17 17 100806 91062 4 1273201 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_5 : entry false policyextraL647k17h17 17 17 91062 84685 4 1210261 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_6 : entry false policyextraL647k17h17 17 17 84685 80395 4 1167229 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_7 : entry false policyextraL647k17h17 17 17 80395 77647 4 1137363 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_8 : entry false policyextraL647k17h17 17 17 77647 75585 4 1117811 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_9 : entry false policyextraL647k17h17 17 17 75585 74266 4 1102911 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_10 : entry false policyextraL647k17h17 17 17 74266 73417 4 1093273 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_11 : entry false policyextraL647k17h17 17 17 73417 72918 4 1087025 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_12 : entry false policyextraL647k17h17 17 17 72918 72630 4 1083335 0 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_14 : entry false policyextraL647k17h17 17 17 72630 68151 4 1081201 0 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_15 : entry false policyextraL647k17h17 17 17 68151 65789 4 1047431 0 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_16 : entry false policyextraL647k17h17 17 17 65789 64530 4 1029177 0 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_17 : entry false policyextraL647k17h17 17 17 64530 63868 4 1019313 0 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_18 : entry false policyextraL647k17h17 17 17 63868 63567 4 1014087 0 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_20 : entry false policyextraL647k17h17 17 17 63567 61149 4 1011701 0 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_21 : entry false policyextraL647k17h17 17 17 61149 59848 4 992335 0 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_22 : entry false policyextraL647k17h17 17 17 59848 59172 4 981757 0 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_23 : entry false policyextraL647k17h17 17 17 59172 58814 4 976213 0 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_25 : entry false policyextraL647k17h17 17 17 58814 57406 4 973265 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_26 : entry false policyextraL647k17h17 17 17 57406 56342 5 961583 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_27 : entry false policyextraL647k17h17 17 17 56342 55529 5 952661 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_28 : entry false policyextraL647k17h17 17 17 55529 54959 5 945785 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_29 : entry false policyextraL647k17h17 17 17 54959 54579 5 940935 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_30 : entry false policyextraL647k17h17 17 17 54579 54289 5 937687 0 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_32 : entry false policyextraL647k17h17 17 17 54289 53362 5 935203 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_33 : entry false policyextraL647k17h17 17 17 53362 52647 5 927211 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_34 : entry false policyextraL647k17h17 17 17 52647 52109 5 920999 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_35 : entry false policyextraL647k17h17 17 17 52109 51730 5 916297 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_36 : entry false policyextraL647k17h17 17 17 51730 51424 5 912971 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_37 : entry false policyextraL647k17h17 17 17 51424 50931 4 910276 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_38 : entry false policyextraL647k17h17 17 17 50931 50029 4 905916 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_39 : entry false policyextraL647k17h17 17 17 50029 48284 4 897888 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_40 : entry false policyextraL647k17h17 17 17 48284 44947 4 882146 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_41 : entry false policyextraL647k17h17 17 17 44947 38544 4 851230 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_42 : entry false policyextraL647k17h17 17 17 38544 25986 4 788506 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_43 : entry false policyextraL647k17h17 17 17 25986 307 4 648008 0 9855 = true := by
  decide +kernel

private theorem partextraL647k17h17_44 : entry false policyextraL647k17h17 17 17 307 0 2 73286 0 9855 = true := by
  decide +kernel

private theorem chainextraL647k17h17_41 : ChainAt false policyextraL647k17h17 17 17 44947 0 9855 :=
  ChainAt.cons partextraL647k17h17_41 (ChainAt.cons partextraL647k17h17_42 (ChainAt.cons partextraL647k17h17_43 (ChainAt.endAt partextraL647k17h17_44)))

private theorem partextraL647k17h17_45 : entry false policyextraL647k17h17 17 17 54289 53235 5 911829 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_46 : entry false policyextraL647k17h17 17 17 53235 52447 5 902291 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_47 : entry false policyextraL647k17h17 17 17 52447 51840 5 895093 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_48 : entry false policyextraL647k17h17 17 17 51840 51369 5 889507 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_49 : entry false policyextraL647k17h17 17 17 51369 50474 4 885148 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_50 : entry false policyextraL647k17h17 17 17 50474 48809 4 876804 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_51 : entry false policyextraL647k17h17 17 17 48809 45603 4 861060 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_52 : entry false policyextraL647k17h17 17 17 45603 39441 4 829878 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_53 : entry false policyextraL647k17h17 17 17 39441 27392 4 766284 9855 19711 = true := by
  decide +kernel

private theorem partextraL647k17h17_54 : entry false policyextraL647k17h17 17 17 27392 2769 4 622762 9855 19711 = true := by
  decide +kernel

private theorem chainextraL647k17h17_55 : ChainAt false policyextraL647k17h17 17 17 2769 9855 19711 :=
  ChainAt.close (by decide +kernel : min 19711 (Maple.exteriorCost 2769) < 9855)

private theorem chainextraL647k17h17_54 : ChainAt false policyextraL647k17h17 17 17 27392 9855 19711 :=
  ChainAt.cons partextraL647k17h17_54 (chainextraL647k17h17_55)

private theorem chainextraL647k17h17_31 : ChainAt false policyextraL647k17h17 17 17 54289 0 19711 :=
  ChainAt.split (mid:=9855) (ChainAt.cons partextraL647k17h17_32 (ChainAt.cons partextraL647k17h17_33 (ChainAt.cons partextraL647k17h17_34 (ChainAt.cons partextraL647k17h17_35 (ChainAt.cons partextraL647k17h17_36 (ChainAt.cons partextraL647k17h17_37 (ChainAt.cons partextraL647k17h17_38 (ChainAt.cons partextraL647k17h17_39 (ChainAt.cons partextraL647k17h17_40 (chainextraL647k17h17_41)))))))))) (ChainAt.cons partextraL647k17h17_45 (ChainAt.cons partextraL647k17h17_46 (ChainAt.cons partextraL647k17h17_47 (ChainAt.cons partextraL647k17h17_48 (ChainAt.cons partextraL647k17h17_49 (ChainAt.cons partextraL647k17h17_50 (ChainAt.cons partextraL647k17h17_51 (ChainAt.cons partextraL647k17h17_52 (ChainAt.cons partextraL647k17h17_53 (chainextraL647k17h17_54))))))))))

private theorem chainextraL647k17h17_27 : ChainAt false policyextraL647k17h17 17 17 56342 0 19711 :=
  ChainAt.cons partextraL647k17h17_27 (ChainAt.cons partextraL647k17h17_28 (ChainAt.cons partextraL647k17h17_29 (ChainAt.cons partextraL647k17h17_30 (chainextraL647k17h17_31))))

private theorem partextraL647k17h17_56 : entry false policyextraL647k17h17 17 17 58814 57349 5 928565 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_57 : entry false policyextraL647k17h17 17 17 57349 56191 5 915235 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_58 : entry false policyextraL647k17h17 17 17 56191 55260 5 904553 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_59 : entry false policyextraL647k17h17 17 17 55260 54599 5 895869 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_60 : entry false policyextraL647k17h17 17 17 54599 54087 5 889649 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_61 : entry false policyextraL647k17h17 17 17 54087 53683 5 884799 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_62 : entry false policyextraL647k17h17 17 17 53683 53378 5 880953 19711 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_64 : entry false policyextraL647k17h17 17 17 53378 52330 5 878037 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_65 : entry false policyextraL647k17h17 17 17 52330 51500 5 867939 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_66 : entry false policyextraL647k17h17 17 17 51500 50320 4 859854 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_67 : entry false policyextraL647k17h17 17 17 50320 48076 4 848220 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_68 : entry false policyextraL647k17h17 17 17 48076 43780 4 825618 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_69 : entry false policyextraL647k17h17 17 17 43780 35479 4 780422 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_70 : entry false policyextraL647k17h17 17 17 35479 18939 4 684130 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_71 : entry false policyextraL647k17h17 17 17 18939 0 3 425886 19711 29567 = true := by
  decide +kernel

private theorem partextraL647k17h17_72 : entry false policyextraL647k17h17 17 17 53378 52007 5 850377 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_73 : entry false policyextraL647k17h17 17 17 52007 50805 4 836332 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_74 : entry false policyextraL647k17h17 17 17 50805 48522 4 823808 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_75 : entry false policyextraL647k17h17 17 17 48522 44125 4 799432 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_76 : entry false policyextraL647k17h17 17 17 44125 35618 4 750056 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_77 : entry false policyextraL647k17h17 17 17 35618 18617 4 642722 29567 39423 = true := by
  decide +kernel

private theorem partextraL647k17h17_78 : entry false policyextraL647k17h17 17 17 18617 0 2 316958 29567 39423 = true := by
  decide +kernel

private theorem chainextraL647k17h17_63 : ChainAt false policyextraL647k17h17 17 17 53378 19711 39423 :=
  ChainAt.split (mid:=29567) (ChainAt.cons partextraL647k17h17_64 (ChainAt.cons partextraL647k17h17_65 (ChainAt.cons partextraL647k17h17_66 (ChainAt.cons partextraL647k17h17_67 (ChainAt.cons partextraL647k17h17_68 (ChainAt.cons partextraL647k17h17_69 (ChainAt.cons partextraL647k17h17_70 (ChainAt.endAt partextraL647k17h17_71)))))))) (ChainAt.cons partextraL647k17h17_72 (ChainAt.cons partextraL647k17h17_73 (ChainAt.cons partextraL647k17h17_74 (ChainAt.cons partextraL647k17h17_75 (ChainAt.cons partextraL647k17h17_76 (ChainAt.cons partextraL647k17h17_77 (ChainAt.endAt partextraL647k17h17_78)))))))

private theorem chainextraL647k17h17_58 : ChainAt false policyextraL647k17h17 17 17 56191 19711 39423 :=
  ChainAt.cons partextraL647k17h17_58 (ChainAt.cons partextraL647k17h17_59 (ChainAt.cons partextraL647k17h17_60 (ChainAt.cons partextraL647k17h17_61 (ChainAt.cons partextraL647k17h17_62 (chainextraL647k17h17_63)))))

private theorem chainextraL647k17h17_24 : ChainAt false policyextraL647k17h17 17 17 58814 0 39423 :=
  ChainAt.split (mid:=19711) (ChainAt.cons partextraL647k17h17_25 (ChainAt.cons partextraL647k17h17_26 (chainextraL647k17h17_27))) (ChainAt.cons partextraL647k17h17_56 (ChainAt.cons partextraL647k17h17_57 (chainextraL647k17h17_58)))

private theorem partextraL647k17h17_79 : entry false policyextraL647k17h17 17 17 63567 61474 4 923419 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_80 : entry false policyextraL647k17h17 17 17 61474 60242 4 903277 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_81 : entry false policyextraL647k17h17 17 17 60242 59426 5 891187 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_82 : entry false policyextraL647k17h17 17 17 59426 58737 5 883077 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_83 : entry false policyextraL647k17h17 17 17 58737 58245 5 876167 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_84 : entry false policyextraL647k17h17 17 17 58245 57879 5 871195 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_85 : entry false policyextraL647k17h17 17 17 57879 57560 5 867475 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_86 : entry false policyextraL647k17h17 17 17 57560 57219 5 864219 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_87 : entry false policyextraL647k17h17 17 17 57219 56954 5 860725 39423 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_89 : entry false policyextraL647k17h17 17 17 56954 55314 5 857997 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_90 : entry false policyextraL647k17h17 17 17 55314 53972 5 840901 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_91 : entry false policyextraL647k17h17 17 17 53972 52866 5 826619 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_92 : entry false policyextraL647k17h17 17 17 52866 52035 5 814639 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_93 : entry false policyextraL647k17h17 17 17 52035 51004 4 805506 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_94 : entry false policyextraL647k17h17 17 17 51004 49029 4 794014 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_95 : entry false policyextraL647k17h17 17 17 49029 45199 4 771464 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_96 : entry false policyextraL647k17h17 17 17 45199 37724 4 725488 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_97 : entry false policyextraL647k17h17 17 17 37724 22737 4 624648 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_98 : entry false policyextraL647k17h17 17 17 22737 0 3 315766 39423 59135 = true := by
  decide +kernel

private theorem partextraL647k17h17_99 : entry false policyextraL647k17h17 17 17 56954 54236 5 793909 59135 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_100 : entry false policyextraL647k17h17 17 17 54236 51818 5 760755 59135 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_101 : entry false policyextraL647k17h17 17 17 51818 49280 4 729744 59135 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_102 : entry false policyextraL647k17h17 17 17 49280 44239 4 695394 59135 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_103 : entry false policyextraL647k17h17 17 17 44239 34178 4 620202 59135 78847 = true := by
  decide +kernel

private theorem partextraL647k17h17_104 : entry false policyextraL647k17h17 17 17 34178 12157 4 417708 59135 78847 = true := by
  decide +kernel

private theorem chainextraL647k17h17_105 : ChainAt false policyextraL647k17h17 17 17 12157 59135 78847 :=
  ChainAt.close (by decide +kernel : min 78847 (Maple.exteriorCost 12157) < 59135)

private theorem chainextraL647k17h17_88 : ChainAt false policyextraL647k17h17 17 17 56954 39423 78847 :=
  ChainAt.split (mid:=59135) (ChainAt.cons partextraL647k17h17_89 (ChainAt.cons partextraL647k17h17_90 (ChainAt.cons partextraL647k17h17_91 (ChainAt.cons partextraL647k17h17_92 (ChainAt.cons partextraL647k17h17_93 (ChainAt.cons partextraL647k17h17_94 (ChainAt.cons partextraL647k17h17_95 (ChainAt.cons partextraL647k17h17_96 (ChainAt.cons partextraL647k17h17_97 (ChainAt.endAt partextraL647k17h17_98)))))))))) (ChainAt.cons partextraL647k17h17_99 (ChainAt.cons partextraL647k17h17_100 (ChainAt.cons partextraL647k17h17_101 (ChainAt.cons partextraL647k17h17_102 (ChainAt.cons partextraL647k17h17_103 (ChainAt.cons partextraL647k17h17_104 (chainextraL647k17h17_105)))))))

private theorem chainextraL647k17h17_86 : ChainAt false policyextraL647k17h17 17 17 57560 39423 78847 :=
  ChainAt.cons partextraL647k17h17_86 (ChainAt.cons partextraL647k17h17_87 (chainextraL647k17h17_88))

private theorem chainextraL647k17h17_19 : ChainAt false policyextraL647k17h17 17 17 63567 0 78847 :=
  ChainAt.split (mid:=39423) (ChainAt.cons partextraL647k17h17_20 (ChainAt.cons partextraL647k17h17_21 (ChainAt.cons partextraL647k17h17_22 (ChainAt.cons partextraL647k17h17_23 (chainextraL647k17h17_24))))) (ChainAt.cons partextraL647k17h17_79 (ChainAt.cons partextraL647k17h17_80 (ChainAt.cons partextraL647k17h17_81 (ChainAt.cons partextraL647k17h17_82 (ChainAt.cons partextraL647k17h17_83 (ChainAt.cons partextraL647k17h17_84 (ChainAt.cons partextraL647k17h17_85 (chainextraL647k17h17_86))))))))

private theorem partextraL647k17h17_106 : entry false policyextraL647k17h17 17 17 72630 68504 4 906665 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_107 : entry false policyextraL647k17h17 17 17 68504 65422 4 861007 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_108 : entry false policyextraL647k17h17 17 17 65422 63058 5 824857 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_109 : entry false policyextraL647k17h17 17 17 63058 60450 5 795735 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_110 : entry false policyextraL647k17h17 17 17 60450 57701 5 761971 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_111 : entry false policyextraL647k17h17 17 17 57701 54737 5 724197 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_112 : entry false policyextraL647k17h17 17 17 54737 51320 5 680399 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_113 : entry false policyextraL647k17h17 17 17 51320 46766 4 624804 78847 1000000 = true := by
  decide +kernel

private theorem partextraL647k17h17_114 : entry false policyextraL647k17h17 17 17 46766 36784 4 538184 78847 1000000 = true := by
  decide +kernel

private theorem chainextraL647k17h17_115 : ChainAt false policyextraL647k17h17 17 17 36784 78847 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36784) < 78847)

private theorem chainextraL647k17h17_13 : ChainAt false policyextraL647k17h17 17 17 72630 0 1000000 :=
  ChainAt.split (mid:=78847) (ChainAt.cons partextraL647k17h17_14 (ChainAt.cons partextraL647k17h17_15 (ChainAt.cons partextraL647k17h17_16 (ChainAt.cons partextraL647k17h17_17 (ChainAt.cons partextraL647k17h17_18 (chainextraL647k17h17_19)))))) (ChainAt.cons partextraL647k17h17_106 (ChainAt.cons partextraL647k17h17_107 (ChainAt.cons partextraL647k17h17_108 (ChainAt.cons partextraL647k17h17_109 (ChainAt.cons partextraL647k17h17_110 (ChainAt.cons partextraL647k17h17_111 (ChainAt.cons partextraL647k17h17_112 (ChainAt.cons partextraL647k17h17_113 (ChainAt.cons partextraL647k17h17_114 (chainextraL647k17h17_115))))))))))

private theorem coverextraL647k17h17 : Covers false policyextraL647k17h17 17 17 :=
  ChainAt.cons partextraL647k17h17_0 (ChainAt.cons partextraL647k17h17_1 (ChainAt.cons partextraL647k17h17_2 (ChainAt.cons partextraL647k17h17_3 (ChainAt.cons partextraL647k17h17_4 (ChainAt.cons partextraL647k17h17_5 (ChainAt.cons partextraL647k17h17_6 (ChainAt.cons partextraL647k17h17_7 (ChainAt.cons partextraL647k17h17_8 (ChainAt.cons partextraL647k17h17_9 (ChainAt.cons partextraL647k17h17_10 (ChainAt.cons partextraL647k17h17_11 (ChainAt.cons partextraL647k17h17_12 (chainextraL647k17h17_13)))))))))))))

theorem rangeextraL647k17h17 : Section 647 660 17 17 :=
  section_of (p:=9540) (u:=100700) (P:=40260) coverextraL647k17h17 tollextraL647k17h17 gainextraL647k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
