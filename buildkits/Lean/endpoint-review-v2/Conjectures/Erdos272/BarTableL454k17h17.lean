module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 454 to 456, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL454k17h17 : Mid.Policy := ⟨454, 456, 36, 17, 12702, 107029, false⟩

private theorem gainL454k17h17 : WorstPoint.Gram.checkGain true 16 39808 454 3 = true := by
  decide +kernel

private theorem tollL454k17h17 : WorstPoint.crestToll policyL454k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL454k17h17_1 : entry false policyL454k17h17 17 17 254000 243887 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL454k17h17_2 : entry false policyL454k17h17 17 17 243887 242146 4 6055986453 0 500000 = true := by
  decide +kernel

private theorem partL454k17h17_4 : entry false policyL454k17h17 17 17 242146 227085 4 5655978989 0 250000 = true := by
  decide +kernel

private theorem partL454k17h17_5 : entry false policyL454k17h17 17 17 227085 216667 4 5655916793 0 250000 = true := by
  decide +kernel

private theorem partL454k17h17_6 : entry false policyL454k17h17 17 17 216667 211442 4 5453872355 0 250000 = true := by
  decide +kernel

private theorem partL454k17h17_7 : entry false policyL454k17h17 17 17 211442 209453 4 5453849767 0 250000 = true := by
  decide +kernel

private theorem partL454k17h17_8 : entry false policyL454k17h17 17 17 209453 208022 4 5453841095 0 250000 = true := by
  decide +kernel

private theorem partL454k17h17_10 : entry false policyL454k17h17 17 17 208022 197530 4 5253834631 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_11 : entry false policyL454k17h17 17 17 197530 189847 4 5051787825 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_12 : entry false policyL454k17h17 17 17 189847 184533 4 5051752909 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_13 : entry false policyL454k17h17 17 17 184533 180012 4 5051728345 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_14 : entry false policyL454k17h17 17 17 180012 176525 4 5051707165 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_15 : entry false policyL454k17h17 17 17 176525 174197 4 4851690447 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_16 : entry false policyL454k17h17 17 17 174197 171387 4 4853679331 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_17 : entry false policyL454k17h17 17 17 171387 170014 4 4853665811 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_18 : entry false policyL454k17h17 17 17 170014 168723 4 4853659165 0 125000 = true := by
  decide +kernel

private theorem partL454k17h17_20 : entry false policyL454k17h17 17 17 168723 159853 4 4853652891 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_21 : entry false policyL454k17h17 17 17 159853 152516 4 4653608919 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_22 : entry false policyL454k17h17 17 17 152516 146974 4 4653571785 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_23 : entry false policyL454k17h17 17 17 146974 142433 5 4653543141 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_24 : entry false policyL454k17h17 17 17 142433 138946 5 4653519265 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_25 : entry false policyL454k17h17 17 17 138946 136133 5 4653500673 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_26 : entry false policyL454k17h17 17 17 136133 134538 5 4653485503 0 62500 = true := by
  decide +kernel

private theorem partL454k17h17_28 : entry false policyL454k17h17 17 17 134538 128051 5 4673476851 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_29 : entry false policyL454k17h17 17 17 128051 122773 5 4673441043 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_30 : entry false policyL454k17h17 17 17 122773 117523 5 4673411233 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_31 : entry false policyL454k17h17 17 17 117523 110635 4 552177928442 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_32 : entry false policyL454k17h17 17 17 110635 100232 4 578401913874 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_33 : entry false policyL454k17h17 17 17 100232 85423 4 618641890018 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_34 : entry false policyL454k17h17 17 17 85423 64847 4 677329851418 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_35 : entry false policyL454k17h17 17 17 64847 37915 4 761871785474 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_36 : entry false policyL454k17h17 17 17 37915 3047 4 878557662428 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_37 : entry false policyL454k17h17 17 17 3047 0 2 225800 0 31250 = true := by
  decide +kernel

private theorem partL454k17h17_38 : entry false policyL454k17h17 17 17 134538 125963 5 4873453139 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_39 : entry false policyL454k17h17 17 17 125963 117527 5 4875402531 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_40 : entry false policyL454k17h17 17 17 117527 110310 5 389917735830 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_41 : entry false policyL454k17h17 17 17 110310 99882 5 416399716322 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_42 : entry false policyL454k17h17 17 17 99882 85150 5 455247685510 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_43 : entry false policyL454k17h17 17 17 85150 65529 5 511367635420 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_44 : entry false policyL454k17h17 17 17 65529 41676 4 640173603424 31250 62500 = true := by
  decide +kernel

private theorem partL454k17h17_45 : entry false policyL454k17h17 17 17 41676 10568 4 716132 31250 62500 = true := by
  decide +kernel

private theorem chainL454k17h17_46 : ChainAt false policyL454k17h17 17 17 10568 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 10568) < 31250)

private theorem chainL454k17h17_27 : ChainAt false policyL454k17h17 17 17 134538 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL454k17h17_28 (ChainAt.cons partL454k17h17_29 (ChainAt.cons partL454k17h17_30 (ChainAt.cons partL454k17h17_31 (ChainAt.cons partL454k17h17_32 (ChainAt.cons partL454k17h17_33 (ChainAt.cons partL454k17h17_34 (ChainAt.cons partL454k17h17_35 (ChainAt.cons partL454k17h17_36 (ChainAt.endAt partL454k17h17_37)))))))))) (ChainAt.cons partL454k17h17_38 (ChainAt.cons partL454k17h17_39 (ChainAt.cons partL454k17h17_40 (ChainAt.cons partL454k17h17_41 (ChainAt.cons partL454k17h17_42 (ChainAt.cons partL454k17h17_43 (ChainAt.cons partL454k17h17_44 (ChainAt.cons partL454k17h17_45 (chainL454k17h17_46)))))))))

private theorem partL454k17h17_47 : entry false policyL454k17h17 17 17 168723 156117 4 4853623207 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_48 : entry false policyL454k17h17 17 17 156117 146612 4 4853553831 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_49 : entry false policyL454k17h17 17 17 146612 139602 4 4853499191 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_50 : entry false policyL454k17h17 17 17 139602 133496 5 4853457449 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_51 : entry false policyL454k17h17 17 17 133496 125930 5 4873420005 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_52 : entry false policyL454k17h17 17 17 125930 119937 5 4873372009 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_53 : entry false policyL454k17h17 17 17 119937 115010 5 4873332629 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_54 : entry false policyL454k17h17 17 17 115010 110789 5 4875299257 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_55 : entry false policyL454k17h17 17 17 110789 107871 5 4875269887 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_56 : entry false policyL454k17h17 17 17 107871 104115 5 311631555884 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_57 : entry false policyL454k17h17 17 17 104115 98823 5 325405542358 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_58 : entry false policyL454k17h17 17 17 98823 91887 5 344963522242 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_59 : entry false policyL454k17h17 17 17 91887 82996 5 370867493750 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_60 : entry false policyL454k17h17 17 17 82996 71801 5 404539452994 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_61 : entry false policyL454k17h17 17 17 71801 57677 5 945134 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_62 : entry false policyL454k17h17 17 17 57677 37323 5 792162 62500 125000 = true := by
  decide +kernel

private theorem partL454k17h17_63 : entry false policyL454k17h17 17 17 37323 1970 4 465848 62500 125000 = true := by
  decide +kernel

private theorem chainL454k17h17_64 : ChainAt false policyL454k17h17 17 17 1970 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 1970) < 62500)

private theorem chainL454k17h17_54 : ChainAt false policyL454k17h17 17 17 115010 62500 125000 :=
  ChainAt.cons partL454k17h17_54 (ChainAt.cons partL454k17h17_55 (ChainAt.cons partL454k17h17_56 (ChainAt.cons partL454k17h17_57 (ChainAt.cons partL454k17h17_58 (ChainAt.cons partL454k17h17_59 (ChainAt.cons partL454k17h17_60 (ChainAt.cons partL454k17h17_61 (ChainAt.cons partL454k17h17_62 (ChainAt.cons partL454k17h17_63 (chainL454k17h17_64))))))))))

private theorem chainL454k17h17_19 : ChainAt false policyL454k17h17 17 17 168723 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL454k17h17_20 (ChainAt.cons partL454k17h17_21 (ChainAt.cons partL454k17h17_22 (ChainAt.cons partL454k17h17_23 (ChainAt.cons partL454k17h17_24 (ChainAt.cons partL454k17h17_25 (ChainAt.cons partL454k17h17_26 (chainL454k17h17_27)))))))) (ChainAt.cons partL454k17h17_47 (ChainAt.cons partL454k17h17_48 (ChainAt.cons partL454k17h17_49 (ChainAt.cons partL454k17h17_50 (ChainAt.cons partL454k17h17_51 (ChainAt.cons partL454k17h17_52 (ChainAt.cons partL454k17h17_53 (chainL454k17h17_54))))))))

private theorem chainL454k17h17_13 : ChainAt false policyL454k17h17 17 17 184533 0 125000 :=
  ChainAt.cons partL454k17h17_13 (ChainAt.cons partL454k17h17_14 (ChainAt.cons partL454k17h17_15 (ChainAt.cons partL454k17h17_16 (ChainAt.cons partL454k17h17_17 (ChainAt.cons partL454k17h17_18 (chainL454k17h17_19))))))

private theorem partL454k17h17_65 : entry false policyL454k17h17 17 17 208022 194060 4 5253806493 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_66 : entry false policyL454k17h17 17 17 194060 182707 4 5253732483 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_67 : entry false policyL454k17h17 17 17 182707 172586 4 5053669243 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_68 : entry false policyL454k17h17 17 17 172586 165636 4 5053610563 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_69 : entry false policyL454k17h17 17 17 165636 160291 4 4853568547 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_70 : entry false policyL454k17h17 17 17 160291 155854 4 4853535455 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_71 : entry false policyL454k17h17 17 17 155854 152291 4 4853507317 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_72 : entry false policyL454k17h17 17 17 152291 147239 4 4853484255 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_73 : entry false policyL454k17h17 17 17 147239 141346 5 4853450789 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_74 : entry false policyL454k17h17 17 17 141346 136463 5 4853410521 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_75 : entry false policyL454k17h17 17 17 136463 132190 5 5055376259 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_76 : entry false policyL454k17h17 17 17 132190 129143 5 5055345201 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_77 : entry false policyL454k17h17 17 17 129143 126520 5 5055322501 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_78 : entry false policyL454k17h17 17 17 126520 124760 5 5075302583 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_79 : entry false policyL454k17h17 17 17 124760 122904 5 5075288989 125000 250000 = true := by
  decide +kernel

private theorem partL454k17h17_81 : entry false policyL454k17h17 17 17 122904 115585 5 4875274255 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_82 : entry false policyL454k17h17 17 17 115585 109419 5 4875214789 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_83 : entry false policyL454k17h17 17 17 109419 104413 5 4875161655 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_84 : entry false policyL454k17h17 17 17 104413 100127 5 4875116093 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_85 : entry false policyL454k17h17 17 17 100127 96486 5 115949186138 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_86 : entry false policyL454k17h17 17 17 96486 92080 5 129125162762 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_87 : entry false policyL454k17h17 17 17 92080 85674 5 986970 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_88 : entry false policyL454k17h17 17 17 85674 76514 5 913244 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_89 : entry false policyL454k17h17 17 17 76514 61131 5 790468 125000 187500 = true := by
  decide +kernel

private theorem partL454k17h17_90 : entry false policyL454k17h17 17 17 61131 31131 5 261412717898 125000 187500 = true := by
  decide +kernel

private theorem chainL454k17h17_91 : ChainAt false policyL454k17h17 17 17 31131 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 31131) < 125000)

private theorem chainL454k17h17_82 : ChainAt false policyL454k17h17 17 17 115585 125000 187500 :=
  ChainAt.cons partL454k17h17_82 (ChainAt.cons partL454k17h17_83 (ChainAt.cons partL454k17h17_84 (ChainAt.cons partL454k17h17_85 (ChainAt.cons partL454k17h17_86 (ChainAt.cons partL454k17h17_87 (ChainAt.cons partL454k17h17_88 (ChainAt.cons partL454k17h17_89 (ChainAt.cons partL454k17h17_90 (chainL454k17h17_91)))))))))

private theorem partL454k17h17_92 : entry false policyL454k17h17 17 17 122904 111702 5 5075164235 187500 250000 = true := by
  decide +kernel

private theorem partL454k17h17_93 : entry false policyL454k17h17 17 17 111702 102215 5 5075039183 187500 250000 = true := by
  decide +kernel

private theorem partL454k17h17_94 : entry false policyL454k17h17 17 17 102215 92397 5 5074910495 187500 250000 = true := by
  decide +kernel

private theorem partL454k17h17_95 : entry false policyL454k17h17 17 17 92397 75851 5 724932 187500 250000 = true := by
  decide +kernel

private theorem chainL454k17h17_96 : ChainAt false policyL454k17h17 17 17 75851 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 75851) < 187500)

private theorem chainL454k17h17_93 : ChainAt false policyL454k17h17 17 17 111702 187500 250000 :=
  ChainAt.cons partL454k17h17_93 (ChainAt.cons partL454k17h17_94 (ChainAt.cons partL454k17h17_95 (chainL454k17h17_96)))

private theorem chainL454k17h17_80 : ChainAt false policyL454k17h17 17 17 122904 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL454k17h17_81 (chainL454k17h17_82)) (ChainAt.cons partL454k17h17_92 (chainL454k17h17_93))

private theorem chainL454k17h17_68 : ChainAt false policyL454k17h17 17 17 172586 125000 250000 :=
  ChainAt.cons partL454k17h17_68 (ChainAt.cons partL454k17h17_69 (ChainAt.cons partL454k17h17_70 (ChainAt.cons partL454k17h17_71 (ChainAt.cons partL454k17h17_72 (ChainAt.cons partL454k17h17_73 (ChainAt.cons partL454k17h17_74 (ChainAt.cons partL454k17h17_75 (ChainAt.cons partL454k17h17_76 (ChainAt.cons partL454k17h17_77 (ChainAt.cons partL454k17h17_78 (ChainAt.cons partL454k17h17_79 (chainL454k17h17_80))))))))))))

private theorem chainL454k17h17_9 : ChainAt false policyL454k17h17 17 17 208022 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL454k17h17_10 (ChainAt.cons partL454k17h17_11 (ChainAt.cons partL454k17h17_12 (chainL454k17h17_13)))) (ChainAt.cons partL454k17h17_65 (ChainAt.cons partL454k17h17_66 (ChainAt.cons partL454k17h17_67 (chainL454k17h17_68))))

private theorem partL454k17h17_97 : entry false policyL454k17h17 17 17 242146 220286 4 1962513 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_98 : entry false policyL454k17h17 17 17 220286 204371 4 5655842789 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_99 : entry false policyL454k17h17 17 17 204371 193862 4 5655743513 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_100 : entry false policyL454k17h17 17 17 193862 188074 4 5453673119 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_101 : entry false policyL454k17h17 17 17 188074 184117 4 5253632387 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_102 : entry false policyL454k17h17 17 17 184117 176818 4 5253603813 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_103 : entry false policyL454k17h17 17 17 176818 166797 4 5255549047 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_104 : entry false policyL454k17h17 17 17 166797 153504 4 5255468771 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_105 : entry false policyL454k17h17 17 17 153504 140399 5 5255350533 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_106 : entry false policyL454k17h17 17 17 140399 125849 5 5255214801 250000 500000 = true := by
  decide +kernel

private theorem partL454k17h17_107 : entry false policyL454k17h17 17 17 125849 107868 5 5275023681 250000 500000 = true := by
  decide +kernel

private theorem chainL454k17h17_108 : ChainAt false policyL454k17h17 17 17 107868 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107868) < 250000)

private theorem chainL454k17h17_106 : ChainAt false policyL454k17h17 17 17 140399 250000 500000 :=
  ChainAt.cons partL454k17h17_106 (ChainAt.cons partL454k17h17_107 (chainL454k17h17_108))

private theorem chainL454k17h17_3 : ChainAt false policyL454k17h17 17 17 242146 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL454k17h17_4 (ChainAt.cons partL454k17h17_5 (ChainAt.cons partL454k17h17_6 (ChainAt.cons partL454k17h17_7 (ChainAt.cons partL454k17h17_8 (chainL454k17h17_9)))))) (ChainAt.cons partL454k17h17_97 (ChainAt.cons partL454k17h17_98 (ChainAt.cons partL454k17h17_99 (ChainAt.cons partL454k17h17_100 (ChainAt.cons partL454k17h17_101 (ChainAt.cons partL454k17h17_102 (ChainAt.cons partL454k17h17_103 (ChainAt.cons partL454k17h17_104 (ChainAt.cons partL454k17h17_105 (chainL454k17h17_106))))))))))

private theorem partL454k17h17_109 : entry false policyL454k17h17 17 17 254000 226149 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL454k17h17_110 : entry false policyL454k17h17 17 17 226149 197247 4 1791375 500000 1000000 = true := by
  decide +kernel

private theorem partL454k17h17_111 : entry false policyL454k17h17 17 17 197247 159149 5 1399909 500000 1000000 = true := by
  decide +kernel

private theorem chainL454k17h17_112 : ChainAt false policyL454k17h17 17 17 159149 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 159149) < 500000)

private theorem chainL454k17h17_0 : ChainAt false policyL454k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL454k17h17_1 (ChainAt.cons partL454k17h17_2 (chainL454k17h17_3))) (ChainAt.cons partL454k17h17_109 (ChainAt.cons partL454k17h17_110 (ChainAt.cons partL454k17h17_111 (chainL454k17h17_112))))

private theorem coverL454k17h17 : Covers false policyL454k17h17 17 17 :=
  chainL454k17h17_0

theorem rangeL454k17h17 : Section 454 456 17 17 :=
  section_of (N:=454) (M:=456) (k:=17) (H:=17) (p:=12702) (u:=107029) (P:=39808) coverL454k17h17 tollL454k17h17 gainL454k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
