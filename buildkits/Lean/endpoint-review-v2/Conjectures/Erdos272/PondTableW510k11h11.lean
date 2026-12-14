module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 510 to 518, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW510k11h11 : Mid.Policy := ⟨510, 518, 37, 11, 8503, 93567, false⟩

private theorem gainW510k11h11 : WorstPoint.Gram.checkGain false 11 20879 510 9 = true := by
  decide +kernel

private theorem tollW510k11h11 : WorstPoint.crestToll policyW510k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW510k11h11_0 : entry false policyW510k11h11 11 11 254000 238179 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_1 : entry false policyW510k11h11 11 11 238179 221933 2 1957145 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_2 : entry false policyW510k11h11 11 11 221933 207390 2 1889393 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_3 : entry false policyW510k11h11 11 11 207390 196712 2 1826605 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_4 : entry false policyW510k11h11 11 11 196712 189297 2 1779091 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_5 : entry false policyW510k11h11 11 11 189297 184395 2 1745333 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_6 : entry false policyW510k11h11 11 11 184395 177485 2 1722651 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_7 : entry false policyW510k11h11 11 11 177485 171855 2 1690161 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_8 : entry false policyW510k11h11 11 11 171855 167121 2 1663217 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_9 : entry false policyW510k11h11 11 11 167121 163519 2 1640219 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_10 : entry false policyW510k11h11 11 11 163519 159891 2 1622501 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_11 : entry false policyW510k11h11 11 11 159891 156885 2 1604457 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_12 : entry false policyW510k11h11 11 11 156885 154434 2 1589351 0 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_14 : entry false policyW510k11h11 11 11 154434 140648 2 1576925 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_15 : entry false policyW510k11h11 11 11 140648 130474 2 1505125 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_16 : entry false policyW510k11h11 11 11 130474 124100 2 1449849 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_17 : entry false policyW510k11h11 11 11 124100 112301 2 1414115 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_18 : entry false policyW510k11h11 11 11 112301 101655 2 1345455 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_19 : entry false policyW510k11h11 11 11 101655 95035 2 1280337 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_20 : entry false policyW510k11h11 11 11 95035 91092 3 1238111 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_21 : entry false policyW510k11h11 11 11 91092 87498 3 1212261 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_22 : entry false policyW510k11h11 11 11 87498 84621 3 1188205 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_23 : entry false policyW510k11h11 11 11 84621 81065 3 1168589 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_24 : entry false policyW510k11h11 11 11 81065 77300 3 1143879 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_25 : entry false policyW510k11h11 11 11 77300 72848 3 1117117 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_26 : entry false policyW510k11h11 11 11 72848 68255 3 1084617 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_27 : entry false policyW510k11h11 11 11 68255 63212 3 1050029 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_28 : entry false policyW510k11h11 11 11 63212 58398 3 1010681 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_29 : entry false policyW510k11h11 11 11 58398 53255 3 971629 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_30 : entry false policyW510k11h11 11 11 53255 48552 3 928083 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_31 : entry false policyW510k11h11 11 11 48552 44358 3 886383 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_32 : entry false policyW510k11h11 11 11 44358 40727 3 847455 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_33 : entry false policyW510k11h11 11 11 40727 37417 3 812239 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_34 : entry false policyW510k11h11 11 11 37417 34850 3 778741 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_35 : entry false policyW510k11h11 11 11 34850 32404 3 751729 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_36 : entry false policyW510k11h11 11 11 32404 30181 3 725047 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_37 : entry false policyW510k11h11 11 11 30181 28407 3 699909 0 190863 = true := by
  decide +kernel

private theorem partW510k11h11_39 : entry false policyW510k11h11 11 11 28407 23944 3 679177 0 29264 = true := by
  decide +kernel

private theorem partW510k11h11_40 : entry false policyW510k11h11 11 11 23944 21160 3 623955 0 29264 = true := by
  decide +kernel

private theorem partW510k11h11_41 : entry false policyW510k11h11 11 11 21160 19345 3 586861 0 29264 = true := by
  decide +kernel

private theorem partW510k11h11_43 : entry false policyW510k11h11 11 11 19345 17121 3 561347 0 14632 = true := by
  decide +kernel

private theorem partW510k11h11_45 : entry false policyW510k11h11 11 11 17121 15113 3 528391 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_46 : entry false policyW510k11h11 11 11 15113 13938 3 496741 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_47 : entry false policyW510k11h11 11 11 13938 13248 3 477239 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_48 : entry false policyW510k11h11 11 11 13248 12793 4 465401 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_49 : entry false policyW510k11h11 11 11 12793 12183 4 457427 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_50 : entry false policyW510k11h11 11 11 12183 11438 4 446509 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_51 : entry false policyW510k11h11 11 11 11438 10377 4 432797 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_52 : entry false policyW510k11h11 11 11 10377 9023 4 412473 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_53 : entry false policyW510k11h11 11 11 9023 4870 3 1140139525096 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_54 : entry false policyW510k11h11 11 11 4870 0 2 284142 0 7316 = true := by
  decide +kernel

private theorem partW510k11h11_55 : entry false policyW510k11h11 11 11 17121 14893 3 483985 7316 14632 = true := by
  decide +kernel

private theorem partW510k11h11_56 : entry false policyW510k11h11 11 11 14893 13583 3 443867 7316 14632 = true := by
  decide +kernel

private theorem partW510k11h11_57 : entry false policyW510k11h11 11 11 13583 12104 4 418399 7316 14632 = true := by
  decide +kernel

private theorem partW510k11h11_58 : entry false policyW510k11h11 11 11 12104 9955 4 387533 7316 14632 = true := by
  decide +kernel

private theorem partW510k11h11_59 : entry false policyW510k11h11 11 11 9955 2500 3 1105213442596 7316 14632 = true := by
  decide +kernel

private theorem chainW510k11h11_60 : ChainAt false policyW510k11h11 11 11 2500 7316 14632 :=
  ChainAt.close (by decide +kernel : min 14632 (Maple.exteriorCost 2500) < 7316)

private theorem chainW510k11h11_44 : ChainAt false policyW510k11h11 11 11 17121 0 14632 :=
  ChainAt.split (mid:=7316) (ChainAt.cons partW510k11h11_45 (ChainAt.cons partW510k11h11_46 (ChainAt.cons partW510k11h11_47 (ChainAt.cons partW510k11h11_48 (ChainAt.cons partW510k11h11_49 (ChainAt.cons partW510k11h11_50 (ChainAt.cons partW510k11h11_51 (ChainAt.cons partW510k11h11_52 (ChainAt.cons partW510k11h11_53 (ChainAt.endAt partW510k11h11_54)))))))))) (ChainAt.cons partW510k11h11_55 (ChainAt.cons partW510k11h11_56 (ChainAt.cons partW510k11h11_57 (ChainAt.cons partW510k11h11_58 (ChainAt.cons partW510k11h11_59 (chainW510k11h11_60))))))

private theorem partW510k11h11_61 : entry false policyW510k11h11 11 11 19345 16038 3 473949 14632 29264 = true := by
  decide +kernel

private theorem partW510k11h11_62 : entry false policyW510k11h11 11 11 16038 13560 4 408977 14632 29264 = true := by
  decide +kernel

private theorem partW510k11h11_63 : entry false policyW510k11h11 11 11 13560 9289 4 351693 14632 29264 = true := by
  decide +kernel

private theorem partW510k11h11_64 : entry false policyW510k11h11 11 11 9289 0 2 1123307337638 14632 29264 = true := by
  decide +kernel

private theorem chainW510k11h11_42 : ChainAt false policyW510k11h11 11 11 19345 0 29264 :=
  ChainAt.split (mid:=14632) (ChainAt.cons partW510k11h11_43 (chainW510k11h11_44)) (ChainAt.cons partW510k11h11_61 (ChainAt.cons partW510k11h11_62 (ChainAt.cons partW510k11h11_63 (ChainAt.endAt partW510k11h11_64))))

private theorem chainW510k11h11_41 : ChainAt false policyW510k11h11 11 11 21160 0 29264 :=
  ChainAt.cons partW510k11h11_41 (chainW510k11h11_42)

private theorem partW510k11h11_65 : entry false policyW510k11h11 11 11 28407 21960 3 536633 29264 190863 = true := by
  decide +kernel

private theorem partW510k11h11_66 : entry false policyW510k11h11 11 11 21960 15727 3 410911 29264 190863 = true := by
  decide +kernel

private theorem partW510k11h11_67 : entry false policyW510k11h11 11 11 15727 2941 4 208255 29264 190863 = true := by
  decide +kernel

private theorem chainW510k11h11_68 : ChainAt false policyW510k11h11 11 11 2941 29264 190863 :=
  ChainAt.close (by decide +kernel : min 190863 (Maple.exteriorCost 2941) < 29264)

private theorem chainW510k11h11_67 : ChainAt false policyW510k11h11 11 11 15727 29264 190863 :=
  ChainAt.cons partW510k11h11_67 (chainW510k11h11_68)

private theorem chainW510k11h11_38 : ChainAt false policyW510k11h11 11 11 28407 0 190863 :=
  ChainAt.split (mid:=29264) (ChainAt.cons partW510k11h11_39 (ChainAt.cons partW510k11h11_40 (chainW510k11h11_41))) (ChainAt.cons partW510k11h11_65 (ChainAt.cons partW510k11h11_66 (chainW510k11h11_67)))

private theorem chainW510k11h11_27 : ChainAt false policyW510k11h11 11 11 68255 0 190863 :=
  ChainAt.cons partW510k11h11_27 (ChainAt.cons partW510k11h11_28 (ChainAt.cons partW510k11h11_29 (ChainAt.cons partW510k11h11_30 (ChainAt.cons partW510k11h11_31 (ChainAt.cons partW510k11h11_32 (ChainAt.cons partW510k11h11_33 (ChainAt.cons partW510k11h11_34 (ChainAt.cons partW510k11h11_35 (ChainAt.cons partW510k11h11_36 (ChainAt.cons partW510k11h11_37 (chainW510k11h11_38)))))))))))

private theorem partW510k11h11_69 : entry false policyW510k11h11 11 11 154434 127218 2 1430641 190863 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_70 : entry false policyW510k11h11 11 11 127218 103196 2 1195615 190863 1000000 = true := by
  decide +kernel

private theorem partW510k11h11_71 : entry false policyW510k11h11 11 11 103196 72357 3 906291 190863 1000000 = true := by
  decide +kernel

private theorem chainW510k11h11_72 : ChainAt false policyW510k11h11 11 11 72357 190863 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 72357) < 190863)

private theorem chainW510k11h11_13 : ChainAt false policyW510k11h11 11 11 154434 0 1000000 :=
  ChainAt.split (mid:=190863) (ChainAt.cons partW510k11h11_14 (ChainAt.cons partW510k11h11_15 (ChainAt.cons partW510k11h11_16 (ChainAt.cons partW510k11h11_17 (ChainAt.cons partW510k11h11_18 (ChainAt.cons partW510k11h11_19 (ChainAt.cons partW510k11h11_20 (ChainAt.cons partW510k11h11_21 (ChainAt.cons partW510k11h11_22 (ChainAt.cons partW510k11h11_23 (ChainAt.cons partW510k11h11_24 (ChainAt.cons partW510k11h11_25 (ChainAt.cons partW510k11h11_26 (chainW510k11h11_27)))))))))))))) (ChainAt.cons partW510k11h11_69 (ChainAt.cons partW510k11h11_70 (ChainAt.cons partW510k11h11_71 (chainW510k11h11_72))))

private theorem coverW510k11h11 : Covers false policyW510k11h11 11 11 :=
  ChainAt.cons partW510k11h11_0 (ChainAt.cons partW510k11h11_1 (ChainAt.cons partW510k11h11_2 (ChainAt.cons partW510k11h11_3 (ChainAt.cons partW510k11h11_4 (ChainAt.cons partW510k11h11_5 (ChainAt.cons partW510k11h11_6 (ChainAt.cons partW510k11h11_7 (ChainAt.cons partW510k11h11_8 (ChainAt.cons partW510k11h11_9 (ChainAt.cons partW510k11h11_10 (ChainAt.cons partW510k11h11_11 (ChainAt.cons partW510k11h11_12 (chainW510k11h11_13)))))))))))))

theorem rangeW510k11h11 : Section false 510 518 11 11 :=
  section_of (N:=510) (M:=518) (k:=11) (H:=11) (p:=8503) (u:=93567) (P:=20879) coverW510k11h11 tollW510k11h11 gainW510k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
