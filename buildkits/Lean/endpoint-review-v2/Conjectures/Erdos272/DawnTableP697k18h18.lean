module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 697 to 702, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP697k18h18 : Mid.Policy := ⟨697, 702, 8, 5, 9035, 97978, false⟩

private theorem gainP697k18h18 : WorstPoint.Gram.checkGain false 18 38837 697 6 = true := by
  decide +kernel

private theorem tollP697k18h18 : WorstPoint.hitToll policyP697k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP697k18h18_0 : entry false policyP697k18h18 18 18 254000 142804 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_1 : entry false policyP697k18h18 18 18 142804 116497 4 1514779 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_2 : entry false policyP697k18h18 18 18 116497 97578 4 1368469 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_3 : entry false policyP697k18h18 18 18 97578 85744 4 1252701 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_4 : entry false policyP697k18h18 18 18 85744 78942 4 1174485 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_5 : entry false policyP697k18h18 18 18 78942 74635 4 1127067 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_6 : entry false policyP697k18h18 18 18 74635 72145 4 1095979 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_7 : entry false policyP697k18h18 18 18 72145 70367 4 1077595 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_8 : entry false policyP697k18h18 18 18 70367 69264 4 1064273 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_9 : entry false policyP697k18h18 18 18 69264 68621 4 1055925 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_10 : entry false policyP697k18h18 18 18 68621 68189 4 1051027 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_11 : entry false policyP697k18h18 18 18 68189 67907 4 1047723 0 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_13 : entry false policyP697k18h18 18 18 67907 63773 5 1045561 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_14 : entry false policyP697k18h18 18 18 63773 61077 5 1013335 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_15 : entry false policyP697k18h18 18 18 61077 59522 5 991753 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_16 : entry false policyP697k18h18 18 18 59522 58487 5 979087 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_17 : entry false policyP697k18h18 18 18 58487 57705 5 970565 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_18 : entry false policyP697k18h18 18 18 57705 57226 5 964077 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_19 : entry false policyP697k18h18 18 18 57226 56907 5 960081 0 73277 = true := by
  decide +kernel

private theorem partP697k18h18_21 : entry false policyP697k18h18 18 18 56907 54558 5 957409 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_22 : entry false policyP697k18h18 18 18 54558 53090 5 937509 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_23 : entry false policyP697k18h18 18 18 53090 50642 4 924852 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_24 : entry false policyP697k18h18 18 18 50642 46147 4 903352 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_25 : entry false policyP697k18h18 18 18 46147 37892 4 862476 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_26 : entry false policyP697k18h18 18 18 37892 22287 4 781836 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_27 : entry false policyP697k18h18 18 18 22287 0 3 600354 0 36638 = true := by
  decide +kernel

private theorem partP697k18h18_28 : entry false policyP697k18h18 18 18 56907 55939 5 957409 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_29 : entry false policyP697k18h18 18 18 55939 55294 5 949259 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_30 : entry false policyP697k18h18 18 18 55294 54914 5 943789 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_31 : entry false policyP697k18h18 18 18 54914 54231 4 940550 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_32 : entry false policyP697k18h18 18 18 54231 52905 4 934704 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_33 : entry false policyP697k18h18 18 18 52905 50574 4 923244 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_34 : entry false policyP697k18h18 18 18 50574 46285 4 902748 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_35 : entry false policyP697k18h18 18 18 46285 38447 4 863758 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_36 : entry false policyP697k18h18 18 18 38447 23756 4 787518 36638 73277 = true := by
  decide +kernel

private theorem partP697k18h18_37 : entry false policyP697k18h18 18 18 23756 0 3 619720 36638 73277 = true := by
  decide +kernel

private theorem chainP697k18h18_34 : ChainAt false policyP697k18h18 18 18 50574 36638 73277 :=
  ChainAt.cons partP697k18h18_34 (ChainAt.cons partP697k18h18_35 (ChainAt.cons partP697k18h18_36 (ChainAt.endAt partP697k18h18_37)))

private theorem chainP697k18h18_20 : ChainAt false policyP697k18h18 18 18 56907 0 73277 :=
  ChainAt.split (mid:=36638) (ChainAt.cons partP697k18h18_21 (ChainAt.cons partP697k18h18_22 (ChainAt.cons partP697k18h18_23 (ChainAt.cons partP697k18h18_24 (ChainAt.cons partP697k18h18_25 (ChainAt.cons partP697k18h18_26 (ChainAt.endAt partP697k18h18_27))))))) (ChainAt.cons partP697k18h18_28 (ChainAt.cons partP697k18h18_29 (ChainAt.cons partP697k18h18_30 (ChainAt.cons partP697k18h18_31 (ChainAt.cons partP697k18h18_32 (ChainAt.cons partP697k18h18_33 (chainP697k18h18_34)))))))

private theorem chainP697k18h18_13 : ChainAt false policyP697k18h18 18 18 67907 0 73277 :=
  ChainAt.cons partP697k18h18_13 (ChainAt.cons partP697k18h18_14 (ChainAt.cons partP697k18h18_15 (ChainAt.cons partP697k18h18_16 (ChainAt.cons partP697k18h18_17 (ChainAt.cons partP697k18h18_18 (ChainAt.cons partP697k18h18_19 (chainP697k18h18_20)))))))

private theorem partP697k18h18_38 : entry false policyP697k18h18 18 18 67907 66322 5 1045561 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_39 : entry false policyP697k18h18 18 18 66322 65137 5 1033325 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_40 : entry false policyP697k18h18 18 18 65137 63929 5 1024081 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_41 : entry false policyP697k18h18 18 18 63929 62977 5 1014569 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_42 : entry false policyP697k18h18 18 18 62977 62164 5 1007011 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_43 : entry false policyP697k18h18 18 18 62164 61575 5 1000511 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_44 : entry false policyP697k18h18 18 18 61575 61098 5 995775 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_45 : entry false policyP697k18h18 18 18 61098 60749 5 991923 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_46 : entry false policyP697k18h18 18 18 60749 60481 5 989095 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_47 : entry false policyP697k18h18 18 18 60481 60164 5 986917 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_48 : entry false policyP697k18h18 18 18 60164 59911 5 984337 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_49 : entry false policyP697k18h18 18 18 59911 59681 5 982271 73277 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_51 : entry false policyP697k18h18 18 18 59681 57892 5 980389 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_52 : entry false policyP697k18h18 18 18 57892 56450 5 965633 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_53 : entry false policyP697k18h18 18 18 56450 55440 5 953571 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_54 : entry false policyP697k18h18 18 18 55440 54275 4 945030 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_55 : entry false policyP697k18h18 18 18 54275 52074 4 935080 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_56 : entry false policyP697k18h18 18 18 52074 48122 4 915990 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_57 : entry false policyP697k18h18 18 18 48122 40662 4 880670 73277 100383 = true := by
  decide +kernel

private theorem partP697k18h18_58 : entry false policyP697k18h18 18 18 40662 25184 4 809794 73277 100383 = true := by
  decide +kernel

private theorem chainP697k18h18_59 : ChainAt false policyP697k18h18 18 18 25184 73277 100383 :=
  ChainAt.close (by decide +kernel : min 100383 (Maple.exteriorCost 25184) < 73277)

private theorem chainP697k18h18_52 : ChainAt false policyP697k18h18 18 18 57892 73277 100383 :=
  ChainAt.cons partP697k18h18_52 (ChainAt.cons partP697k18h18_53 (ChainAt.cons partP697k18h18_54 (ChainAt.cons partP697k18h18_55 (ChainAt.cons partP697k18h18_56 (ChainAt.cons partP697k18h18_57 (ChainAt.cons partP697k18h18_58 (chainP697k18h18_59)))))))

private theorem partP697k18h18_60 : entry false policyP697k18h18 18 18 59681 57110 5 980389 100383 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_61 : entry false policyP697k18h18 18 18 57110 54333 5 959109 100383 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_62 : entry false policyP697k18h18 18 18 54333 50027 4 935578 100383 1000000 = true := by
  decide +kernel

private theorem partP697k18h18_63 : entry false policyP697k18h18 18 18 50027 40673 4 897870 100383 1000000 = true := by
  decide +kernel

private theorem chainP697k18h18_64 : ChainAt false policyP697k18h18 18 18 40673 100383 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 40673) < 100383)

private theorem chainP697k18h18_61 : ChainAt false policyP697k18h18 18 18 57110 100383 1000000 :=
  ChainAt.cons partP697k18h18_61 (ChainAt.cons partP697k18h18_62 (ChainAt.cons partP697k18h18_63 (chainP697k18h18_64)))

private theorem chainP697k18h18_50 : ChainAt false policyP697k18h18 18 18 59681 73277 1000000 :=
  ChainAt.split (mid:=100383) (ChainAt.cons partP697k18h18_51 (chainP697k18h18_52)) (ChainAt.cons partP697k18h18_60 (chainP697k18h18_61))

private theorem chainP697k18h18_38 : ChainAt false policyP697k18h18 18 18 67907 73277 1000000 :=
  ChainAt.cons partP697k18h18_38 (ChainAt.cons partP697k18h18_39 (ChainAt.cons partP697k18h18_40 (ChainAt.cons partP697k18h18_41 (ChainAt.cons partP697k18h18_42 (ChainAt.cons partP697k18h18_43 (ChainAt.cons partP697k18h18_44 (ChainAt.cons partP697k18h18_45 (ChainAt.cons partP697k18h18_46 (ChainAt.cons partP697k18h18_47 (ChainAt.cons partP697k18h18_48 (ChainAt.cons partP697k18h18_49 (chainP697k18h18_50))))))))))))

private theorem chainP697k18h18_12 : ChainAt false policyP697k18h18 18 18 67907 0 1000000 :=
  ChainAt.split (mid:=73277) (chainP697k18h18_13) (chainP697k18h18_38)

private theorem coverP697k18h18 : Covers false policyP697k18h18 18 18 :=
  ChainAt.cons partP697k18h18_0 (ChainAt.cons partP697k18h18_1 (ChainAt.cons partP697k18h18_2 (ChainAt.cons partP697k18h18_3 (ChainAt.cons partP697k18h18_4 (ChainAt.cons partP697k18h18_5 (ChainAt.cons partP697k18h18_6 (ChainAt.cons partP697k18h18_7 (ChainAt.cons partP697k18h18_8 (ChainAt.cons partP697k18h18_9 (ChainAt.cons partP697k18h18_10 (ChainAt.cons partP697k18h18_11 (chainP697k18h18_12))))))))))))

theorem rangeP697k18h18 : Section false 697 702 18 18 :=
  section_of (p:=9035) (u:=97978) (P:=38837) coverP697k18h18 tollP697k18h18 gainP697k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
