module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL647k19h19 : Mid.Policy := ⟨647, 660, 8, 5, 10246, 102822, false⟩

private theorem gainL647k19h19 : WorstPoint.Gram.checkGain true 18 45862 647 14 = true := by
  decide +kernel

private theorem tollL647k19h19 : WorstPoint.hitToll policyL647k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL647k19h19_0 : entry false policyL647k19h19 19 19 254000 157400 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_1 : entry false policyL647k19h19 19 19 157400 141706 4 1590149 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_2 : entry false policyL647k19h19 19 19 141706 134046 5 1508957 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_3 : entry false policyL647k19h19 19 19 134046 129846 5 1467693 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_4 : entry false policyL647k19h19 19 19 129846 127419 5 1444569 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_5 : entry false policyL647k19h19 19 19 127419 125975 5 1431033 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_6 : entry false policyL647k19h19 19 19 125975 125228 5 1422921 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_7 : entry false policyL647k19h19 19 19 125228 124744 5 1418705 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_8 : entry false policyL647k19h19 19 19 124744 120317 5 1415967 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_9 : entry false policyL647k19h19 19 19 120317 116258 5 1390671 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_10 : entry false policyL647k19h19 19 19 116258 112216 5 1367067 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_11 : entry false policyL647k19h19 19 19 112216 109456 5 1343149 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_12 : entry false policyL647k19h19 19 19 109456 107374 5 1326567 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_13 : entry false policyL647k19h19 19 19 107374 105761 5 1313921 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_14 : entry false policyL647k19h19 19 19 105761 104589 5 1304039 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_15 : entry false policyL647k19h19 19 19 104589 103792 5 1296811 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_16 : entry false policyL647k19h19 19 19 103792 103127 5 1291873 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_17 : entry false policyL647k19h19 19 19 103127 102724 5 1287737 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_18 : entry false policyL647k19h19 19 19 102724 102479 5 1285225 0 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_20 : entry false policyL647k19h19 19 19 102479 96205 5 1283695 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_21 : entry false policyL647k19h19 19 19 96205 92528 5 1243879 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_22 : entry false policyL647k19h19 19 19 92528 90560 5 1219939 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_23 : entry false policyL647k19h19 19 19 90560 89536 5 1206929 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_24 : entry false policyL647k19h19 19 19 89536 88995 5 1200105 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_25 : entry false policyL647k19h19 19 19 88995 88680 5 1196483 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_26 : entry false policyL647k19h19 19 19 88680 88301 5 1194369 0 115916 = true := by
  decide +kernel

private theorem partL647k19h19_28 : entry false policyL647k19h19 19 19 88301 84900 5 1191821 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_29 : entry false policyL647k19h19 19 19 84900 82945 5 1168707 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_30 : entry false policyL647k19h19 19 19 82945 80982 5 1155208 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_31 : entry false policyL647k19h19 19 19 80982 78170 5 1141494 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_32 : entry false policyL647k19h19 19 19 78170 74121 5 1121556 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_33 : entry false policyL647k19h19 19 19 74121 68251 5 1092208 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_34 : entry false policyL647k19h19 19 19 68251 59604 5 1048196 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_35 : entry false policyL647k19h19 19 19 59604 46923 5 979758 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_36 : entry false policyL647k19h19 19 19 46923 27560 4 869670 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_37 : entry false policyL647k19h19 19 19 27560 0 4 667250 0 57958 = true := by
  decide +kernel

private theorem partL647k19h19_38 : entry false policyL647k19h19 19 19 88301 85659 5 1100233 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_39 : entry false policyL647k19h19 19 19 85659 84012 5 1078449 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_40 : entry false policyL647k19h19 19 19 84012 83077 5 1064615 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_41 : entry false policyL647k19h19 19 19 83077 82517 5 1056671 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_42 : entry false policyL647k19h19 19 19 82517 82069 5 1051879 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_43 : entry false policyL647k19h19 19 19 82069 81741 5 1048028 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_44 : entry false policyL647k19h19 19 19 81741 81284 5 1045200 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_45 : entry false policyL647k19h19 19 19 81284 80616 5 1041244 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_46 : entry false policyL647k19h19 19 19 80616 79566 5 1035430 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_47 : entry false policyL647k19h19 19 19 79566 78105 5 1026216 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_48 : entry false policyL647k19h19 19 19 78105 76075 5 1013238 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_49 : entry false policyL647k19h19 19 19 76075 73135 5 994886 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_50 : entry false policyL647k19h19 19 19 73135 68987 5 967606 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_51 : entry false policyL647k19h19 19 19 68987 62892 5 927550 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_52 : entry false policyL647k19h19 19 19 62892 54016 5 864800 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_53 : entry false policyL647k19h19 19 19 54016 40668 5 762568 57958 115916 = true := by
  decide +kernel

private theorem partL647k19h19_54 : entry false policyL647k19h19 19 19 40668 16201 5 566846 57958 115916 = true := by
  decide +kernel

private theorem chainL647k19h19_55 : ChainAt false policyL647k19h19 19 19 16201 57958 115916 :=
  ChainAt.close (by decide +kernel : min 115916 (Maple.exteriorCost 16201) < 57958)

private theorem chainL647k19h19_51 : ChainAt false policyL647k19h19 19 19 68987 57958 115916 :=
  ChainAt.cons partL647k19h19_51 (ChainAt.cons partL647k19h19_52 (ChainAt.cons partL647k19h19_53 (ChainAt.cons partL647k19h19_54 (chainL647k19h19_55))))

private theorem chainL647k19h19_27 : ChainAt false policyL647k19h19 19 19 88301 0 115916 :=
  ChainAt.split (mid:=57958) (ChainAt.cons partL647k19h19_28 (ChainAt.cons partL647k19h19_29 (ChainAt.cons partL647k19h19_30 (ChainAt.cons partL647k19h19_31 (ChainAt.cons partL647k19h19_32 (ChainAt.cons partL647k19h19_33 (ChainAt.cons partL647k19h19_34 (ChainAt.cons partL647k19h19_35 (ChainAt.cons partL647k19h19_36 (ChainAt.endAt partL647k19h19_37)))))))))) (ChainAt.cons partL647k19h19_38 (ChainAt.cons partL647k19h19_39 (ChainAt.cons partL647k19h19_40 (ChainAt.cons partL647k19h19_41 (ChainAt.cons partL647k19h19_42 (ChainAt.cons partL647k19h19_43 (ChainAt.cons partL647k19h19_44 (ChainAt.cons partL647k19h19_45 (ChainAt.cons partL647k19h19_46 (ChainAt.cons partL647k19h19_47 (ChainAt.cons partL647k19h19_48 (ChainAt.cons partL647k19h19_49 (ChainAt.cons partL647k19h19_50 (chainL647k19h19_51))))))))))))))

private theorem partL647k19h19_56 : entry false policyL647k19h19 19 19 102479 97450 5 1110295 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_57 : entry false policyL647k19h19 19 19 97450 93631 5 1063055 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_58 : entry false policyL647k19h19 19 19 93631 90353 5 1025297 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_59 : entry false policyL647k19h19 19 19 90353 87779 5 991385 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_60 : entry false policyL647k19h19 19 19 87779 85494 5 963651 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_61 : entry false policyL647k19h19 19 19 85494 83611 5 938115 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_62 : entry false policyL647k19h19 19 19 83611 82114 5 916351 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_63 : entry false policyL647k19h19 19 19 82114 80741 5 898541 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_64 : entry false policyL647k19h19 19 19 80741 79378 5 881775 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_65 : entry false policyL647k19h19 19 19 79378 78077 5 864688 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_66 : entry false policyL647k19h19 19 19 78077 75919 5 847936 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_67 : entry false policyL647k19h19 19 19 75919 72217 5 819090 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_68 : entry false policyL647k19h19 19 19 72217 65835 5 765966 115916 1000000 = true := by
  decide +kernel

private theorem partL647k19h19_69 : entry false policyL647k19h19 19 19 65835 54248 5 659036 115916 1000000 = true := by
  decide +kernel

private theorem chainL647k19h19_70 : ChainAt false policyL647k19h19 19 19 54248 115916 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 54248) < 115916)

private theorem chainL647k19h19_63 : ChainAt false policyL647k19h19 19 19 82114 115916 1000000 :=
  ChainAt.cons partL647k19h19_63 (ChainAt.cons partL647k19h19_64 (ChainAt.cons partL647k19h19_65 (ChainAt.cons partL647k19h19_66 (ChainAt.cons partL647k19h19_67 (ChainAt.cons partL647k19h19_68 (ChainAt.cons partL647k19h19_69 (chainL647k19h19_70)))))))

private theorem chainL647k19h19_19 : ChainAt false policyL647k19h19 19 19 102479 0 1000000 :=
  ChainAt.split (mid:=115916) (ChainAt.cons partL647k19h19_20 (ChainAt.cons partL647k19h19_21 (ChainAt.cons partL647k19h19_22 (ChainAt.cons partL647k19h19_23 (ChainAt.cons partL647k19h19_24 (ChainAt.cons partL647k19h19_25 (ChainAt.cons partL647k19h19_26 (chainL647k19h19_27)))))))) (ChainAt.cons partL647k19h19_56 (ChainAt.cons partL647k19h19_57 (ChainAt.cons partL647k19h19_58 (ChainAt.cons partL647k19h19_59 (ChainAt.cons partL647k19h19_60 (ChainAt.cons partL647k19h19_61 (ChainAt.cons partL647k19h19_62 (chainL647k19h19_63))))))))

private theorem chainL647k19h19_13 : ChainAt false policyL647k19h19 19 19 107374 0 1000000 :=
  ChainAt.cons partL647k19h19_13 (ChainAt.cons partL647k19h19_14 (ChainAt.cons partL647k19h19_15 (ChainAt.cons partL647k19h19_16 (ChainAt.cons partL647k19h19_17 (ChainAt.cons partL647k19h19_18 (chainL647k19h19_19))))))

private theorem coverL647k19h19 : Covers false policyL647k19h19 19 19 :=
  ChainAt.cons partL647k19h19_0 (ChainAt.cons partL647k19h19_1 (ChainAt.cons partL647k19h19_2 (ChainAt.cons partL647k19h19_3 (ChainAt.cons partL647k19h19_4 (ChainAt.cons partL647k19h19_5 (ChainAt.cons partL647k19h19_6 (ChainAt.cons partL647k19h19_7 (ChainAt.cons partL647k19h19_8 (ChainAt.cons partL647k19h19_9 (ChainAt.cons partL647k19h19_10 (ChainAt.cons partL647k19h19_11 (ChainAt.cons partL647k19h19_12 (chainL647k19h19_13)))))))))))))

theorem rangeL647k19h19 : Section 647 660 19 19 :=
  section_of (p:=10246) (u:=102822) (P:=45862) coverL647k19h19 tollL647k19h19 gainL647k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
