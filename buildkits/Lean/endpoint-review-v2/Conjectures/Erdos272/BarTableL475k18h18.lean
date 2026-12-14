module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 499, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k18h18 : Mid.Policy := ⟨475, 499, 36, 18, 12953, 105958, false⟩

private theorem gainL475k18h18 : WorstPoint.Gram.checkGain true 17 41288 475 25 = true := by
  decide +kernel

private theorem tollL475k18h18 : WorstPoint.crestToll policyL475k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k18h18_1 : entry false policyL475k18h18 18 18 254000 248763 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL475k18h18_3 : entry false policyL475k18h18 18 18 248763 233403 5 5854005855 0 250000 = true := by
  decide +kernel

private theorem partL475k18h18_4 : entry false policyL475k18h18 18 18 233403 228129 5 5855943327 0 250000 = true := by
  decide +kernel

private theorem partL475k18h18_5 : entry false policyL475k18h18 18 18 228129 221104 5 5855921371 0 250000 = true := by
  decide +kernel

private theorem partL475k18h18_6 : entry false policyL475k18h18 18 18 221104 218093 5 5653891521 0 250000 = true := by
  decide +kernel

private theorem partL475k18h18_7 : entry false policyL475k18h18 18 18 218093 216379 5 5655878673 0 250000 = true := by
  decide +kernel

private theorem partL475k18h18_9 : entry false policyL475k18h18 18 18 216379 206382 5 5455871119 0 125000 = true := by
  decide +kernel

private theorem partL475k18h18_10 : entry false policyL475k18h18 18 18 206382 200599 5 5455827627 0 125000 = true := by
  decide +kernel

private theorem partL475k18h18_11 : entry false policyL475k18h18 18 18 200599 196598 4 5253801785 0 125000 = true := by
  decide +kernel

private theorem partL475k18h18_12 : entry false policyL475k18h18 18 18 196598 194981 4 5253783829 0 125000 = true := by
  decide +kernel

private theorem partL475k18h18_14 : entry false policyL475k18h18 18 18 194981 184785 5 5253776521 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_15 : entry false policyL475k18h18 18 18 184785 175133 5 5053729519 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_16 : entry false policyL475k18h18 18 18 175133 167778 5 5053684009 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_17 : entry false policyL475k18h18 18 18 167778 161564 5 5053648483 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_18 : entry false policyL475k18h18 18 18 161564 156742 5 5053617855 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_19 : entry false policyL475k18h18 18 18 156742 152683 5 4853593481 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_20 : entry false policyL475k18h18 18 18 152683 149627 5 4853572841 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_21 : entry false policyL475k18h18 18 18 149627 147429 5 4853557119 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_22 : entry false policyL475k18h18 18 18 147429 145650 5 4853545713 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_23 : entry false policyL475k18h18 18 18 145650 144231 5 4853536419 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_24 : entry false policyL475k18h18 18 18 144231 142842 5 4853528965 0 62500 = true := by
  decide +kernel

private theorem partL475k18h18_26 : entry false policyL475k18h18 18 18 142842 136621 5 4873521651 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_27 : entry false policyL475k18h18 18 18 136621 130545 5 430611914102 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_28 : entry false policyL475k18h18 18 18 130545 122089 5 452455902696 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_29 : entry false policyL475k18h18 18 18 122089 109718 5 483221885870 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_30 : entry false policyL475k18h18 18 18 109718 91570 5 529029858978 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_31 : entry false policyL475k18h18 18 18 91570 66732 5 598061813482 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_32 : entry false policyL475k18h18 18 18 66732 35268 5 696459734760 0 31250 = true := by
  decide +kernel

private theorem partL475k18h18_33 : entry false policyL475k18h18 18 18 35268 0 4 756192 0 31250 = true := by
  decide +kernel

private theorem chainL475k18h18_27 : ChainAt false policyL475k18h18 18 18 136621 0 31250 :=
  ChainAt.cons partL475k18h18_27 (ChainAt.cons partL475k18h18_28 (ChainAt.cons partL475k18h18_29 (ChainAt.cons partL475k18h18_30 (ChainAt.cons partL475k18h18_31 (ChainAt.cons partL475k18h18_32 (ChainAt.endAt partL475k18h18_33))))))

private theorem partL475k18h18_34 : entry false policyL475k18h18 18 18 142842 136396 5 5055500625 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_35 : entry false policyL475k18h18 18 18 136396 130292 5 317709776698 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_36 : entry false policyL475k18h18 18 18 130292 121099 5 339365762806 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_37 : entry false policyL475k18h18 18 18 121099 107763 5 372381740454 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_38 : entry false policyL475k18h18 18 18 107763 89193 5 421175704452 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_39 : entry false policyL475k18h18 18 18 89193 65049 5 491011645246 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_40 : entry false policyL475k18h18 18 18 65049 35477 5 585457544412 31250 62500 = true := by
  decide +kernel

private theorem partL475k18h18_41 : entry false policyL475k18h18 18 18 35477 0 4 634544 31250 62500 = true := by
  decide +kernel

private theorem chainL475k18h18_35 : ChainAt false policyL475k18h18 18 18 136396 31250 62500 :=
  ChainAt.cons partL475k18h18_35 (ChainAt.cons partL475k18h18_36 (ChainAt.cons partL475k18h18_37 (ChainAt.cons partL475k18h18_38 (ChainAt.cons partL475k18h18_39 (ChainAt.cons partL475k18h18_40 (ChainAt.endAt partL475k18h18_41))))))

private theorem chainL475k18h18_25 : ChainAt false policyL475k18h18 18 18 142842 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL475k18h18_26 (chainL475k18h18_27)) (ChainAt.cons partL475k18h18_34 (chainL475k18h18_35))

private theorem partL475k18h18_42 : entry false policyL475k18h18 18 18 194981 183072 4 5253758621 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_43 : entry false policyL475k18h18 18 18 183072 170532 5 5053698633 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_44 : entry false policyL475k18h18 18 18 170532 161177 5 5053633099 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_45 : entry false policyL475k18h18 18 18 161177 153252 5 5053582277 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_46 : entry false policyL475k18h18 18 18 153252 147237 5 5053537785 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_47 : entry false policyL475k18h18 18 18 147237 143262 5 5053503051 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_48 : entry false policyL475k18h18 18 18 143262 139686 5 5053479605 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_49 : entry false policyL475k18h18 18 18 139686 136052 5 5055458159 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_50 : entry false policyL475k18h18 18 18 136052 131487 5 5075436021 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_51 : entry false policyL475k18h18 18 18 131487 127236 5 5075407639 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_52 : entry false policyL475k18h18 18 18 127236 122265 5 237507613060 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_53 : entry false policyL475k18h18 18 18 122265 115772 5 255153598358 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_54 : entry false policyL475k18h18 18 18 115772 107150 5 278413578018 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_55 : entry false policyL475k18h18 18 18 107150 95386 5 309681548746 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_56 : entry false policyL475k18h18 18 18 95386 80345 5 353077503764 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_57 : entry false policyL475k18h18 18 18 80345 62548 5 409875434942 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_58 : entry false policyL475k18h18 18 18 62548 39690 5 848606 62500 125000 = true := by
  decide +kernel

private theorem partL475k18h18_59 : entry false policyL475k18h18 18 18 39690 2355 5 518156 62500 125000 = true := by
  decide +kernel

private theorem chainL475k18h18_60 : ChainAt false policyL475k18h18 18 18 2355 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 2355) < 62500)

private theorem chainL475k18h18_55 : ChainAt false policyL475k18h18 18 18 107150 62500 125000 :=
  ChainAt.cons partL475k18h18_55 (ChainAt.cons partL475k18h18_56 (ChainAt.cons partL475k18h18_57 (ChainAt.cons partL475k18h18_58 (ChainAt.cons partL475k18h18_59 (chainL475k18h18_60)))))

private theorem chainL475k18h18_13 : ChainAt false policyL475k18h18 18 18 194981 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL475k18h18_14 (ChainAt.cons partL475k18h18_15 (ChainAt.cons partL475k18h18_16 (ChainAt.cons partL475k18h18_17 (ChainAt.cons partL475k18h18_18 (ChainAt.cons partL475k18h18_19 (ChainAt.cons partL475k18h18_20 (ChainAt.cons partL475k18h18_21 (ChainAt.cons partL475k18h18_22 (ChainAt.cons partL475k18h18_23 (ChainAt.cons partL475k18h18_24 (chainL475k18h18_25)))))))))))) (ChainAt.cons partL475k18h18_42 (ChainAt.cons partL475k18h18_43 (ChainAt.cons partL475k18h18_44 (ChainAt.cons partL475k18h18_45 (ChainAt.cons partL475k18h18_46 (ChainAt.cons partL475k18h18_47 (ChainAt.cons partL475k18h18_48 (ChainAt.cons partL475k18h18_49 (ChainAt.cons partL475k18h18_50 (ChainAt.cons partL475k18h18_51 (ChainAt.cons partL475k18h18_52 (ChainAt.cons partL475k18h18_53 (ChainAt.cons partL475k18h18_54 (chainL475k18h18_55))))))))))))))

private theorem partL475k18h18_61 : entry false policyL475k18h18 18 18 216379 202463 5 5455849343 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_62 : entry false policyL475k18h18 18 18 202463 193867 4 5455777661 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_63 : entry false policyL475k18h18 18 18 193867 185834 5 5455731637 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_64 : entry false policyL475k18h18 18 18 185834 180535 5 5253687085 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_65 : entry false policyL475k18h18 18 18 180535 174646 5 5253657057 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_66 : entry false policyL475k18h18 18 18 174646 170349 5 5255622913 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_67 : entry false policyL475k18h18 18 18 170349 166949 5 5255597449 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_68 : entry false policyL475k18h18 18 18 166949 164839 5 5255576951 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_69 : entry false policyL475k18h18 18 18 164839 162718 5 5255564067 125000 250000 = true := by
  decide +kernel

private theorem partL475k18h18_71 : entry false policyL475k18h18 18 18 162718 153725 5 5053550785 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_72 : entry false policyL475k18h18 18 18 153725 144883 5 5053493789 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_73 : entry false policyL475k18h18 18 18 144883 135853 5 5055435057 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_74 : entry false policyL475k18h18 18 18 135853 128400 5 5075371897 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_75 : entry false policyL475k18h18 18 18 128400 122411 5 5075316911 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_76 : entry false policyL475k18h18 18 18 122411 117280 5 32591298074 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_77 : entry false policyL475k18h18 18 18 117280 110446 5 50503274512 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_78 : entry false policyL475k18h18 18 18 110446 101721 5 74579240422 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_79 : entry false policyL475k18h18 18 18 101721 91061 5 105695191380 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_80 : entry false policyL475k18h18 18 18 91061 77191 5 975748 125000 187500 = true := by
  decide +kernel

private theorem partL475k18h18_81 : entry false policyL475k18h18 18 18 77191 56572 5 800488 125000 187500 = true := by
  decide +kernel

private theorem chainL475k18h18_82 : ChainAt false policyL475k18h18 18 18 56572 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 56572) < 125000)

private theorem chainL475k18h18_79 : ChainAt false policyL475k18h18 18 18 101721 125000 187500 :=
  ChainAt.cons partL475k18h18_79 (ChainAt.cons partL475k18h18_80 (ChainAt.cons partL475k18h18_81 (chainL475k18h18_82)))

private theorem partL475k18h18_83 : entry false policyL475k18h18 18 18 162718 149295 5 5255500655 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_84 : entry false policyL475k18h18 18 18 149295 137652 5 5255399823 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_85 : entry false policyL475k18h18 18 18 137652 128140 5 5275303457 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_86 : entry false policyL475k18h18 18 18 128140 120000 5 5275216459 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_87 : entry false policyL475k18h18 18 18 120000 113147 5 5275134025 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_88 : entry false policyL475k18h18 18 18 113147 105269 5 1051550 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_89 : entry false policyL475k18h18 18 18 105269 92961 5 950026 187500 250000 = true := by
  decide +kernel

private theorem partL475k18h18_90 : entry false policyL475k18h18 18 18 92961 70946 5 737774 187500 250000 = true := by
  decide +kernel

private theorem chainL475k18h18_91 : ChainAt false policyL475k18h18 18 18 70946 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 70946) < 187500)

private theorem chainL475k18h18_70 : ChainAt false policyL475k18h18 18 18 162718 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL475k18h18_71 (ChainAt.cons partL475k18h18_72 (ChainAt.cons partL475k18h18_73 (ChainAt.cons partL475k18h18_74 (ChainAt.cons partL475k18h18_75 (ChainAt.cons partL475k18h18_76 (ChainAt.cons partL475k18h18_77 (ChainAt.cons partL475k18h18_78 (chainL475k18h18_79))))))))) (ChainAt.cons partL475k18h18_83 (ChainAt.cons partL475k18h18_84 (ChainAt.cons partL475k18h18_85 (ChainAt.cons partL475k18h18_86 (ChainAt.cons partL475k18h18_87 (ChainAt.cons partL475k18h18_88 (ChainAt.cons partL475k18h18_89 (ChainAt.cons partL475k18h18_90 (chainL475k18h18_91)))))))))

private theorem chainL475k18h18_65 : ChainAt false policyL475k18h18 18 18 180535 125000 250000 :=
  ChainAt.cons partL475k18h18_65 (ChainAt.cons partL475k18h18_66 (ChainAt.cons partL475k18h18_67 (ChainAt.cons partL475k18h18_68 (ChainAt.cons partL475k18h18_69 (chainL475k18h18_70)))))

private theorem chainL475k18h18_8 : ChainAt false policyL475k18h18 18 18 216379 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k18h18_9 (ChainAt.cons partL475k18h18_10 (ChainAt.cons partL475k18h18_11 (ChainAt.cons partL475k18h18_12 (chainL475k18h18_13))))) (ChainAt.cons partL475k18h18_61 (ChainAt.cons partL475k18h18_62 (ChainAt.cons partL475k18h18_63 (ChainAt.cons partL475k18h18_64 (chainL475k18h18_65)))))

private theorem partL475k18h18_92 : entry false policyL475k18h18 18 18 248763 224369 5 1998391 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_93 : entry false policyL475k18h18 18 18 224369 208999 5 5855867287 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_94 : entry false policyL475k18h18 18 18 208999 202260 4 5855773387 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_95 : entry false policyL475k18h18 18 18 202260 195251 5 5855729937 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_96 : entry false policyL475k18h18 18 18 195251 191638 5 5653682839 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_97 : entry false policyL475k18h18 18 18 191638 189852 5 5653657915 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_98 : entry false policyL475k18h18 18 18 189852 188513 5 5455645195 250000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_100 : entry false policyL475k18h18 18 18 188513 178201 5 5455635715 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_101 : entry false policyL475k18h18 18 18 178201 165373 5 5255559645 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_102 : entry false policyL475k18h18 18 18 165373 151798 5 5255456811 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_103 : entry false policyL475k18h18 18 18 151798 141117 5 5455334329 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_104 : entry false policyL475k18h18 18 18 141117 129332 5 5455223107 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_105 : entry false policyL475k18h18 18 18 129332 115882 5 5475075553 250000 375000 = true := by
  decide +kernel

private theorem partL475k18h18_106 : entry false policyL475k18h18 18 18 115882 98016 5 827664 250000 375000 = true := by
  decide +kernel

private theorem chainL475k18h18_107 : ChainAt false policyL475k18h18 18 18 98016 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 98016) < 250000)

private theorem chainL475k18h18_102 : ChainAt false policyL475k18h18 18 18 165373 250000 375000 :=
  ChainAt.cons partL475k18h18_102 (ChainAt.cons partL475k18h18_103 (ChainAt.cons partL475k18h18_104 (ChainAt.cons partL475k18h18_105 (ChainAt.cons partL475k18h18_106 (chainL475k18h18_107)))))

private theorem partL475k18h18_108 : entry false policyL475k18h18 18 18 188513 169292 5 1515731 375000 500000 = true := by
  decide +kernel

private theorem partL475k18h18_109 : entry false policyL475k18h18 18 18 169292 146850 5 1275743 375000 500000 = true := by
  decide +kernel

private theorem chainL475k18h18_110 : ChainAt false policyL475k18h18 18 18 146850 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 146850) < 375000)

private theorem chainL475k18h18_99 : ChainAt false policyL475k18h18 18 18 188513 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL475k18h18_100 (ChainAt.cons partL475k18h18_101 (chainL475k18h18_102))) (ChainAt.cons partL475k18h18_108 (ChainAt.cons partL475k18h18_109 (chainL475k18h18_110)))

private theorem chainL475k18h18_2 : ChainAt false policyL475k18h18 18 18 248763 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k18h18_3 (ChainAt.cons partL475k18h18_4 (ChainAt.cons partL475k18h18_5 (ChainAt.cons partL475k18h18_6 (ChainAt.cons partL475k18h18_7 (chainL475k18h18_8)))))) (ChainAt.cons partL475k18h18_92 (ChainAt.cons partL475k18h18_93 (ChainAt.cons partL475k18h18_94 (ChainAt.cons partL475k18h18_95 (ChainAt.cons partL475k18h18_96 (ChainAt.cons partL475k18h18_97 (ChainAt.cons partL475k18h18_98 (chainL475k18h18_99))))))))

private theorem partL475k18h18_111 : entry false policyL475k18h18 18 18 254000 229926 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k18h18_112 : entry false policyL475k18h18 18 18 229926 201394 5 1828905 500000 1000000 = true := by
  decide +kernel

private theorem partL475k18h18_113 : entry false policyL475k18h18 18 18 201394 166384 5 1476493 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k18h18_114 : ChainAt false policyL475k18h18 18 18 166384 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166384) < 500000)

private theorem chainL475k18h18_0 : ChainAt false policyL475k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k18h18_1 (chainL475k18h18_2)) (ChainAt.cons partL475k18h18_111 (ChainAt.cons partL475k18h18_112 (ChainAt.cons partL475k18h18_113 (chainL475k18h18_114))))

private theorem coverL475k18h18 : Covers false policyL475k18h18 18 18 :=
  chainL475k18h18_0

theorem rangeL475k18h18 : Section 475 499 18 18 :=
  section_of (N:=475) (M:=499) (k:=18) (H:=18) (p:=12953) (u:=105958) (P:=41288) coverL475k18h18 tollL475k18h18 gainL475k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
