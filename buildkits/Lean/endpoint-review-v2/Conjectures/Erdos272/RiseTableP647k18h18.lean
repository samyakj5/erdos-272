module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 647 to 660, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP647k18h18 : Mid.Policy := ⟨647, 660, 8, 5, 9760, 98439, false⟩

private theorem gainP647k18h18 : WorstPoint.Gram.checkGain false 18 38041 647 14 = true := by
  decide +kernel

private theorem tollP647k18h18 : WorstPoint.hitToll policyP647k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP647k18h18_0 : entry false policyP647k18h18 18 18 254000 155685 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_1 : entry false policyP647k18h18 18 18 155685 130953 4 1581479 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_2 : entry false policyP647k18h18 18 18 130953 118471 4 1450699 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_3 : entry false policyP647k18h18 18 18 118471 105456 4 1379987 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_4 : entry false policyP647k18h18 18 18 105456 96574 4 1302161 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_5 : entry false policyP647k18h18 18 18 96574 90914 4 1246257 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_6 : entry false policyP647k18h18 18 18 90914 87594 4 1209279 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_7 : entry false policyP647k18h18 18 18 87594 85610 5 1187053 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_8 : entry false policyP647k18h18 18 18 85610 83960 5 1173569 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_9 : entry false policyP647k18h18 18 18 83960 82827 5 1162237 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_10 : entry false policyP647k18h18 18 18 82827 81753 5 1154389 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_11 : entry false policyP647k18h18 18 18 81753 80944 5 1146901 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_12 : entry false policyP647k18h18 18 18 80944 80371 5 1141229 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_13 : entry false policyP647k18h18 18 18 80371 79948 5 1137193 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_14 : entry false policyP647k18h18 18 18 79948 79649 5 1134205 0 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_16 : entry false policyP647k18h18 18 18 79649 74533 5 1132089 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_17 : entry false policyP647k18h18 18 18 74533 71218 5 1095231 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_18 : entry false policyP647k18h18 18 18 71218 69172 5 1070671 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_19 : entry false policyP647k18h18 18 18 69172 67668 5 1055225 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_20 : entry false policyP647k18h18 18 18 67668 66718 5 1043725 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_21 : entry false policyP647k18h18 18 18 66718 66139 5 1036395 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_22 : entry false policyP647k18h18 18 18 66139 65821 5 1031903 0 87264 = true := by
  decide +kernel

private theorem partP647k18h18_24 : entry false policyP647k18h18 18 18 65821 63060 5 1029427 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_25 : entry false policyP647k18h18 18 18 63060 61317 5 1007673 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_26 : entry false policyP647k18h18 18 18 61317 60216 5 993693 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_27 : entry false policyP647k18h18 18 18 60216 59313 4 984758 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_28 : entry false policyP647k18h18 18 18 59313 57823 4 977372 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_29 : entry false policyP647k18h18 18 18 57823 55348 4 965058 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_30 : entry false policyP647k18h18 18 18 55348 51146 4 944248 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_31 : entry false policyP647k18h18 18 18 51146 44014 4 907820 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_32 : entry false policyP647k18h18 18 18 44014 31606 4 842382 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_33 : entry false policyP647k18h18 18 18 31606 9457 4 714324 0 43632 = true := by
  decide +kernel

private theorem partP647k18h18_34 : entry false policyP647k18h18 18 18 9457 0 2 392190 0 43632 = true := by
  decide +kernel

private theorem chainP647k18h18_27 : ChainAt false policyP647k18h18 18 18 60216 0 43632 :=
  ChainAt.cons partP647k18h18_27 (ChainAt.cons partP647k18h18_28 (ChainAt.cons partP647k18h18_29 (ChainAt.cons partP647k18h18_30 (ChainAt.cons partP647k18h18_31 (ChainAt.cons partP647k18h18_32 (ChainAt.cons partP647k18h18_33 (ChainAt.endAt partP647k18h18_34)))))))

private theorem partP647k18h18_35 : entry false policyP647k18h18 18 18 65821 62930 5 934087 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_36 : entry false policyP647k18h18 18 18 62930 60890 5 906211 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_37 : entry false policyP647k18h18 18 18 60890 59509 5 885953 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_38 : entry false policyP647k18h18 18 18 59509 58529 5 871941 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_39 : entry false policyP647k18h18 18 18 58529 57209 4 861842 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_40 : entry false policyP647k18h18 18 18 57209 54918 4 848028 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_41 : entry false policyP647k18h18 18 18 54918 51078 4 823436 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_42 : entry false policyP647k18h18 18 18 51078 44564 4 780252 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_43 : entry false policyP647k18h18 18 18 44564 33323 4 700042 43632 87264 = true := by
  decide +kernel

private theorem partP647k18h18_44 : entry false policyP647k18h18 18 18 33323 11551 4 528332 43632 87264 = true := by
  decide +kernel

private theorem chainP647k18h18_45 : ChainAt false policyP647k18h18 18 18 11551 43632 87264 :=
  ChainAt.close (by decide +kernel : min 87264 (Maple.exteriorCost 11551) < 43632)

private theorem chainP647k18h18_38 : ChainAt false policyP647k18h18 18 18 59509 43632 87264 :=
  ChainAt.cons partP647k18h18_38 (ChainAt.cons partP647k18h18_39 (ChainAt.cons partP647k18h18_40 (ChainAt.cons partP647k18h18_41 (ChainAt.cons partP647k18h18_42 (ChainAt.cons partP647k18h18_43 (ChainAt.cons partP647k18h18_44 (chainP647k18h18_45)))))))

private theorem chainP647k18h18_23 : ChainAt false policyP647k18h18 18 18 65821 0 87264 :=
  ChainAt.split (mid:=43632) (ChainAt.cons partP647k18h18_24 (ChainAt.cons partP647k18h18_25 (ChainAt.cons partP647k18h18_26 (chainP647k18h18_27)))) (ChainAt.cons partP647k18h18_35 (ChainAt.cons partP647k18h18_36 (ChainAt.cons partP647k18h18_37 (chainP647k18h18_38))))

private theorem partP647k18h18_46 : entry false policyP647k18h18 18 18 79649 74094 5 956661 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_47 : entry false policyP647k18h18 18 18 74094 69161 5 897349 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_48 : entry false policyP647k18h18 18 18 69161 64680 5 840243 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_49 : entry false policyP647k18h18 18 18 64680 60600 5 783723 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_50 : entry false policyP647k18h18 18 18 60600 56578 5 727227 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_51 : entry false policyP647k18h18 18 18 56578 52319 4 665168 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_52 : entry false policyP647k18h18 18 18 52319 44043 4 589374 87264 1000000 = true := by
  decide +kernel

private theorem partP647k18h18_53 : entry false policyP647k18h18 18 18 44043 25519 5 370176 87264 1000000 = true := by
  decide +kernel

private theorem chainP647k18h18_54 : ChainAt false policyP647k18h18 18 18 25519 87264 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 25519) < 87264)

private theorem chainP647k18h18_15 : ChainAt false policyP647k18h18 18 18 79649 0 1000000 :=
  ChainAt.split (mid:=87264) (ChainAt.cons partP647k18h18_16 (ChainAt.cons partP647k18h18_17 (ChainAt.cons partP647k18h18_18 (ChainAt.cons partP647k18h18_19 (ChainAt.cons partP647k18h18_20 (ChainAt.cons partP647k18h18_21 (ChainAt.cons partP647k18h18_22 (chainP647k18h18_23)))))))) (ChainAt.cons partP647k18h18_46 (ChainAt.cons partP647k18h18_47 (ChainAt.cons partP647k18h18_48 (ChainAt.cons partP647k18h18_49 (ChainAt.cons partP647k18h18_50 (ChainAt.cons partP647k18h18_51 (ChainAt.cons partP647k18h18_52 (ChainAt.cons partP647k18h18_53 (chainP647k18h18_54)))))))))

private theorem chainP647k18h18_13 : ChainAt false policyP647k18h18 18 18 80371 0 1000000 :=
  ChainAt.cons partP647k18h18_13 (ChainAt.cons partP647k18h18_14 (chainP647k18h18_15))

private theorem coverP647k18h18 : Covers false policyP647k18h18 18 18 :=
  ChainAt.cons partP647k18h18_0 (ChainAt.cons partP647k18h18_1 (ChainAt.cons partP647k18h18_2 (ChainAt.cons partP647k18h18_3 (ChainAt.cons partP647k18h18_4 (ChainAt.cons partP647k18h18_5 (ChainAt.cons partP647k18h18_6 (ChainAt.cons partP647k18h18_7 (ChainAt.cons partP647k18h18_8 (ChainAt.cons partP647k18h18_9 (ChainAt.cons partP647k18h18_10 (ChainAt.cons partP647k18h18_11 (ChainAt.cons partP647k18h18_12 (chainP647k18h18_13)))))))))))))

theorem rangeP647k18h18 : Section false 647 660 18 18 :=
  section_of (p:=9760) (u:=98439) (P:=38041) coverP647k18h18 tollP647k18h18 gainP647k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
