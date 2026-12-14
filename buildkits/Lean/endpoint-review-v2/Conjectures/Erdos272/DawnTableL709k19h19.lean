module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 709 to 714, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL709k19h19 : Mid.Policy := ⟨709, 714, 8, 5, 9324, 101776, false⟩

private theorem gainL709k19h19 : WorstPoint.Gram.checkGain true 18 46508 709 6 = true := by
  decide +kernel

private theorem tollL709k19h19 : WorstPoint.hitToll policyL709k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL709k19h19_0 : entry false policyL709k19h19 19 19 254000 142402 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_1 : entry false policyL709k19h19 19 19 142402 122906 4 1512649 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_2 : entry false policyL709k19h19 19 19 122906 109137 5 1405521 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_3 : entry false policyL709k19h19 19 19 109137 98729 5 1324637 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_4 : entry false policyL709k19h19 19 19 98729 92157 5 1260049 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_5 : entry false policyL709k19h19 19 19 92157 88269 5 1217497 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_6 : entry false policyL709k19h19 19 19 88269 85537 5 1191605 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_7 : entry false policyL709k19h19 19 19 85537 83787 5 1173071 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_8 : entry false policyL709k19h19 19 19 83787 82751 5 1161041 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_9 : entry false policyL709k19h19 19 19 82751 82171 5 1153861 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_10 : entry false policyL709k19h19 19 19 82171 81625 5 1149821 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_11 : entry false policyL709k19h19 19 19 81625 81325 5 1146005 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_12 : entry false policyL709k19h19 19 19 81325 81099 5 1143903 0 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_14 : entry false policyL709k19h19 19 19 81099 76363 5 1142317 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_15 : entry false policyL709k19h19 19 19 76363 73946 5 1108557 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_16 : entry false policyL709k19h19 19 19 73946 72570 5 1090923 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_17 : entry false policyL709k19h19 19 19 72570 71836 5 1080755 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_18 : entry false policyL709k19h19 19 19 71836 71362 4 1075290 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_19 : entry false policyL709k19h19 19 19 71362 70576 4 1071748 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_20 : entry false policyL709k19h19 19 19 70576 69289 4 1065846 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_21 : entry false policyL709k19h19 19 19 69289 67150 4 1056114 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_22 : entry false policyL709k19h19 19 19 67150 63824 4 1039734 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_23 : entry false policyL709k19h19 19 19 63824 58638 4 1013738 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_24 : entry false policyL709k19h19 19 19 58638 50376 4 971812 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_25 : entry false policyL709k19h19 19 19 50376 37189 4 900984 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_26 : entry false policyL709k19h19 19 19 37189 14537 4 774578 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_27 : entry false policyL709k19h19 19 19 14537 0 2 485478 0 89025 = true := by
  decide +kernel

private theorem partL709k19h19_28 : entry false policyL709k19h19 19 19 81099 79761 5 1142317 89025 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_29 : entry false policyL709k19h19 19 19 79761 78793 5 1132881 89025 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_30 : entry false policyL709k19h19 19 19 78793 78210 5 1126005 89025 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_31 : entry false policyL709k19h19 19 19 78210 77824 5 1121845 89025 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_32 : entry false policyL709k19h19 19 19 77824 77578 5 1119081 89025 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_34 : entry false policyL709k19h19 19 19 77578 75354 5 1117315 89025 129275 = true := by
  decide +kernel

private theorem partL709k19h19_35 : entry false policyL709k19h19 19 19 75354 74120 5 1101229 89025 129275 = true := by
  decide +kernel

private theorem partL709k19h19_36 : entry false policyL709k19h19 19 19 74120 73235 5 1092201 89025 129275 = true := by
  decide +kernel

private theorem partL709k19h19_37 : entry false policyL709k19h19 19 19 73235 72677 5 1085681 89025 129275 = true := by
  decide +kernel

private theorem partL709k19h19_38 : entry false policyL709k19h19 19 19 72677 72371 5 1081549 89025 129275 = true := by
  decide +kernel

private theorem partL709k19h19_40 : entry false policyL709k19h19 19 19 72371 70774 5 1079277 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_41 : entry false policyL709k19h19 19 19 70774 69080 4 1067336 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_42 : entry false policyL709k19h19 19 19 69080 66344 4 1054524 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_43 : entry false policyL709k19h19 19 19 66344 62009 4 1033494 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_44 : entry false policyL709k19h19 19 19 62009 55012 4 999266 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_45 : entry false policyL709k19h19 19 19 55012 43538 4 941386 89025 109150 = true := by
  decide +kernel

private theorem partL709k19h19_46 : entry false policyL709k19h19 19 19 43538 21417 4 837832 89025 109150 = true := by
  decide +kernel

private theorem chainL709k19h19_47 : ChainAt false policyL709k19h19 19 19 21417 89025 109150 :=
  ChainAt.close (by decide +kernel : min 109150 (Maple.exteriorCost 21417) < 89025)

private theorem chainL709k19h19_41 : ChainAt false policyL709k19h19 19 19 70774 89025 109150 :=
  ChainAt.cons partL709k19h19_41 (ChainAt.cons partL709k19h19_42 (ChainAt.cons partL709k19h19_43 (ChainAt.cons partL709k19h19_44 (ChainAt.cons partL709k19h19_45 (ChainAt.cons partL709k19h19_46 (chainL709k19h19_47))))))

private theorem partL709k19h19_48 : entry false policyL709k19h19 19 19 72371 70993 5 1079277 109150 129275 = true := by
  decide +kernel

private theorem partL709k19h19_49 : entry false policyL709k19h19 19 19 70993 69735 4 1068982 109150 129275 = true := by
  decide +kernel

private theorem partL709k19h19_50 : entry false policyL709k19h19 19 19 69735 67495 4 1059496 109150 129275 = true := by
  decide +kernel

private theorem partL709k19h19_51 : entry false policyL709k19h19 19 19 67495 63932 4 1042392 109150 129275 = true := by
  decide +kernel

private theorem partL709k19h19_52 : entry false policyL709k19h19 19 19 63932 58196 4 1014592 109150 129275 = true := by
  decide +kernel

private theorem partL709k19h19_53 : entry false policyL709k19h19 19 19 58196 48097 4 968154 109150 129275 = true := by
  decide +kernel

private theorem chainL709k19h19_54 : ChainAt false policyL709k19h19 19 19 48097 109150 129275 :=
  ChainAt.close (by decide +kernel : min 129275 (Maple.exteriorCost 48097) < 109150)

private theorem chainL709k19h19_49 : ChainAt false policyL709k19h19 19 19 70993 109150 129275 :=
  ChainAt.cons partL709k19h19_49 (ChainAt.cons partL709k19h19_50 (ChainAt.cons partL709k19h19_51 (ChainAt.cons partL709k19h19_52 (ChainAt.cons partL709k19h19_53 (chainL709k19h19_54)))))

private theorem chainL709k19h19_39 : ChainAt false policyL709k19h19 19 19 72371 89025 129275 :=
  ChainAt.split (mid:=109150) (ChainAt.cons partL709k19h19_40 (chainL709k19h19_41)) (ChainAt.cons partL709k19h19_48 (chainL709k19h19_49))

private theorem partL709k19h19_55 : entry false policyL709k19h19 19 19 77578 75587 5 1117315 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_56 : entry false policyL709k19h19 19 19 75587 73969 5 1102925 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_57 : entry false policyL709k19h19 19 19 73969 72349 5 1091091 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_58 : entry false policyL709k19h19 19 19 72349 70995 5 1079113 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_59 : entry false policyL709k19h19 19 19 70995 69623 5 1068997 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_60 : entry false policyL709k19h19 19 19 69623 67088 4 1058648 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_61 : entry false policyL709k19h19 19 19 67088 62541 4 1039256 129275 1000000 = true := by
  decide +kernel

private theorem partL709k19h19_62 : entry false policyL709k19h19 19 19 62541 53707 5 1003528 129275 1000000 = true := by
  decide +kernel

private theorem chainL709k19h19_63 : ChainAt false policyL709k19h19 19 19 53707 129275 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 53707) < 129275)

private theorem chainL709k19h19_62 : ChainAt false policyL709k19h19 19 19 62541 129275 1000000 :=
  ChainAt.cons partL709k19h19_62 (chainL709k19h19_63)

private theorem chainL709k19h19_33 : ChainAt false policyL709k19h19 19 19 77578 89025 1000000 :=
  ChainAt.split (mid:=129275) (ChainAt.cons partL709k19h19_34 (ChainAt.cons partL709k19h19_35 (ChainAt.cons partL709k19h19_36 (ChainAt.cons partL709k19h19_37 (ChainAt.cons partL709k19h19_38 (chainL709k19h19_39)))))) (ChainAt.cons partL709k19h19_55 (ChainAt.cons partL709k19h19_56 (ChainAt.cons partL709k19h19_57 (ChainAt.cons partL709k19h19_58 (ChainAt.cons partL709k19h19_59 (ChainAt.cons partL709k19h19_60 (ChainAt.cons partL709k19h19_61 (chainL709k19h19_62))))))))

private theorem chainL709k19h19_13 : ChainAt false policyL709k19h19 19 19 81099 0 1000000 :=
  ChainAt.split (mid:=89025) (ChainAt.cons partL709k19h19_14 (ChainAt.cons partL709k19h19_15 (ChainAt.cons partL709k19h19_16 (ChainAt.cons partL709k19h19_17 (ChainAt.cons partL709k19h19_18 (ChainAt.cons partL709k19h19_19 (ChainAt.cons partL709k19h19_20 (ChainAt.cons partL709k19h19_21 (ChainAt.cons partL709k19h19_22 (ChainAt.cons partL709k19h19_23 (ChainAt.cons partL709k19h19_24 (ChainAt.cons partL709k19h19_25 (ChainAt.cons partL709k19h19_26 (ChainAt.endAt partL709k19h19_27)))))))))))))) (ChainAt.cons partL709k19h19_28 (ChainAt.cons partL709k19h19_29 (ChainAt.cons partL709k19h19_30 (ChainAt.cons partL709k19h19_31 (ChainAt.cons partL709k19h19_32 (chainL709k19h19_33))))))

private theorem coverL709k19h19 : Covers false policyL709k19h19 19 19 :=
  ChainAt.cons partL709k19h19_0 (ChainAt.cons partL709k19h19_1 (ChainAt.cons partL709k19h19_2 (ChainAt.cons partL709k19h19_3 (ChainAt.cons partL709k19h19_4 (ChainAt.cons partL709k19h19_5 (ChainAt.cons partL709k19h19_6 (ChainAt.cons partL709k19h19_7 (ChainAt.cons partL709k19h19_8 (ChainAt.cons partL709k19h19_9 (ChainAt.cons partL709k19h19_10 (ChainAt.cons partL709k19h19_11 (ChainAt.cons partL709k19h19_12 (chainL709k19h19_13)))))))))))))

theorem rangeL709k19h19 : Section 709 714 19 19 :=
  section_of (p:=9324) (u:=101776) (P:=46508) coverL709k19h19 tollL709k19h19 gainL709k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
