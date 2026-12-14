module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 715 to 727, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL715k20h20 : Mid.Policy := ⟨715, 727, 8, 5, 9500, 102287, false⟩

private theorem gainL715k20h20 : WorstPoint.Gram.checkGain true 19 48815 715 13 = true := by
  decide +kernel

private theorem tollL715k20h20 : WorstPoint.hitToll policyL715k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL715k20h20_0 : entry false policyL715k20h20 20 20 254000 145262 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_1 : entry false policyL715k20h20 20 20 145262 127447 5 1527733 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_2 : entry false policyL715k20h20 20 20 127447 119782 5 1431191 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_3 : entry false policyL715k20h20 20 20 119782 110036 5 1387583 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_4 : entry false policyL715k20h20 20 20 110036 103253 5 1330069 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_5 : entry false policyL715k20h20 20 20 103253 98963 5 1288523 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_6 : entry false policyL715k20h20 20 20 98963 96425 5 1261537 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_7 : entry false policyL715k20h20 20 20 96425 94961 5 1245297 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_8 : entry false policyL715k20h20 20 20 94961 94162 5 1235831 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_9 : entry false policyL715k20h20 20 20 94162 93709 5 1230635 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_10 : entry false policyL715k20h20 20 20 93709 93435 5 1227679 0 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_12 : entry false policyL715k20h20 20 20 93435 88164 5 1225887 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_13 : entry false policyL715k20h20 20 20 88164 85550 5 1190899 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_14 : entry false policyL715k20h20 20 20 85550 82709 5 1173158 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_15 : entry false policyL715k20h20 20 20 82709 78934 5 1153568 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_16 : entry false policyL715k20h20 20 20 78934 74103 5 1127008 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_17 : entry false policyL715k20h20 20 20 74103 67495 5 1092076 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_18 : entry false policyL715k20h20 20 20 67495 58685 5 1042392 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_19 : entry false policyL715k20h20 20 20 58685 46699 5 972200 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_20 : entry false policyL715k20h20 20 20 46699 28963 5 867600 0 104317 = true := by
  decide +kernel

private theorem partL715k20h20_21 : entry false policyL715k20h20 20 20 28963 0 4 683942 0 104317 = true := by
  decide +kernel

private theorem chainL715k20h20_13 : ChainAt false policyL715k20h20 20 20 88164 0 104317 :=
  ChainAt.cons partL715k20h20_13 (ChainAt.cons partL715k20h20_14 (ChainAt.cons partL715k20h20_15 (ChainAt.cons partL715k20h20_16 (ChainAt.cons partL715k20h20_17 (ChainAt.cons partL715k20h20_18 (ChainAt.cons partL715k20h20_19 (ChainAt.cons partL715k20h20_20 (ChainAt.endAt partL715k20h20_21))))))))

private theorem partL715k20h20_22 : entry false policyL715k20h20 20 20 93435 92299 5 1225887 104317 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_23 : entry false policyL715k20h20 20 20 92299 91247 5 1218433 104317 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_24 : entry false policyL715k20h20 20 20 91247 90631 5 1211487 104317 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_25 : entry false policyL715k20h20 20 20 90631 90261 5 1207401 104317 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_27 : entry false policyL715k20h20 20 20 90261 87704 5 1204941 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_28 : entry false policyL715k20h20 20 20 87704 86486 5 1187797 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_29 : entry false policyL715k20h20 20 20 86486 85717 5 1179543 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_30 : entry false policyL715k20h20 20 20 85717 84895 5 1174300 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_31 : entry false policyL715k20h20 20 20 84895 83903 5 1168670 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_32 : entry false policyL715k20h20 20 20 83903 82497 5 1161842 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_33 : entry false policyL715k20h20 20 20 82497 80714 5 1152092 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_34 : entry false policyL715k20h20 20 20 80714 78458 5 1139610 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_35 : entry false policyL715k20h20 20 20 78458 75447 5 1123616 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_36 : entry false policyL715k20h20 20 20 75447 71126 5 1101906 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_37 : entry false policyL715k20h20 20 20 71126 65319 5 1069980 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_38 : entry false policyL715k20h20 20 20 65319 56092 5 1025504 104317 152485 = true := by
  decide +kernel

private theorem partL715k20h20_39 : entry false policyL715k20h20 20 20 56092 40008 5 950550 104317 152485 = true := by
  decide +kernel

private theorem chainL715k20h20_40 : ChainAt false policyL715k20h20 20 20 40008 104317 152485 :=
  ChainAt.close (by decide +kernel : min 152485 (Maple.exteriorCost 40008) < 104317)

private theorem chainL715k20h20_37 : ChainAt false policyL715k20h20 20 20 71126 104317 152485 :=
  ChainAt.cons partL715k20h20_37 (ChainAt.cons partL715k20h20_38 (ChainAt.cons partL715k20h20_39 (chainL715k20h20_40)))

private theorem partL715k20h20_41 : entry false policyL715k20h20 20 20 90261 88412 5 1204941 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_42 : entry false policyL715k20h20 20 20 88412 87126 5 1192569 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_43 : entry false policyL715k20h20 20 20 87126 86271 5 1183887 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_44 : entry false policyL715k20h20 20 20 86271 85512 5 1178079 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_45 : entry false policyL715k20h20 20 20 85512 85000 5 1172899 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_46 : entry false policyL715k20h20 20 20 85000 84430 5 1169392 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_47 : entry false policyL715k20h20 20 20 84430 83596 5 1165474 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_48 : entry false policyL715k20h20 20 20 83596 82166 5 1159720 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_49 : entry false policyL715k20h20 20 20 82166 79955 5 1149786 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_50 : entry false policyL715k20h20 20 20 79955 76464 5 1134254 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_51 : entry false policyL715k20h20 20 20 76464 70526 5 1109286 152485 1000000 = true := by
  decide +kernel

private theorem partL715k20h20_52 : entry false policyL715k20h20 20 20 70526 58743 5 1065470 152485 1000000 = true := by
  decide +kernel

private theorem chainL715k20h20_53 : ChainAt false policyL715k20h20 20 20 58743 152485 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58743) < 152485)

private theorem chainL715k20h20_51 : ChainAt false policyL715k20h20 20 20 76464 152485 1000000 :=
  ChainAt.cons partL715k20h20_51 (ChainAt.cons partL715k20h20_52 (chainL715k20h20_53))

private theorem chainL715k20h20_26 : ChainAt false policyL715k20h20 20 20 90261 104317 1000000 :=
  ChainAt.split (mid:=152485) (ChainAt.cons partL715k20h20_27 (ChainAt.cons partL715k20h20_28 (ChainAt.cons partL715k20h20_29 (ChainAt.cons partL715k20h20_30 (ChainAt.cons partL715k20h20_31 (ChainAt.cons partL715k20h20_32 (ChainAt.cons partL715k20h20_33 (ChainAt.cons partL715k20h20_34 (ChainAt.cons partL715k20h20_35 (ChainAt.cons partL715k20h20_36 (chainL715k20h20_37))))))))))) (ChainAt.cons partL715k20h20_41 (ChainAt.cons partL715k20h20_42 (ChainAt.cons partL715k20h20_43 (ChainAt.cons partL715k20h20_44 (ChainAt.cons partL715k20h20_45 (ChainAt.cons partL715k20h20_46 (ChainAt.cons partL715k20h20_47 (ChainAt.cons partL715k20h20_48 (ChainAt.cons partL715k20h20_49 (ChainAt.cons partL715k20h20_50 (chainL715k20h20_51)))))))))))

private theorem chainL715k20h20_23 : ChainAt false policyL715k20h20 20 20 92299 104317 1000000 :=
  ChainAt.cons partL715k20h20_23 (ChainAt.cons partL715k20h20_24 (ChainAt.cons partL715k20h20_25 (chainL715k20h20_26)))

private theorem chainL715k20h20_11 : ChainAt false policyL715k20h20 20 20 93435 0 1000000 :=
  ChainAt.split (mid:=104317) (ChainAt.cons partL715k20h20_12 (chainL715k20h20_13)) (ChainAt.cons partL715k20h20_22 (chainL715k20h20_23))

private theorem coverL715k20h20 : Covers false policyL715k20h20 20 20 :=
  ChainAt.cons partL715k20h20_0 (ChainAt.cons partL715k20h20_1 (ChainAt.cons partL715k20h20_2 (ChainAt.cons partL715k20h20_3 (ChainAt.cons partL715k20h20_4 (ChainAt.cons partL715k20h20_5 (ChainAt.cons partL715k20h20_6 (ChainAt.cons partL715k20h20_7 (ChainAt.cons partL715k20h20_8 (ChainAt.cons partL715k20h20_9 (ChainAt.cons partL715k20h20_10 (chainL715k20h20_11)))))))))))

theorem rangeL715k20h20 : Section 715 727 20 20 :=
  section_of (p:=9500) (u:=102287) (P:=48815) coverL715k20h20 tollL715k20h20 gainL715k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
