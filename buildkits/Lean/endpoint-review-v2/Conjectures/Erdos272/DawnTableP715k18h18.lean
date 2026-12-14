module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 715 to 739, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP715k18h18 : Mid.Policy := ⟨715, 739, 8, 5, 8911, 97333, false⟩

private theorem gainP715k18h18 : WorstPoint.Gram.checkGain false 18 38701 715 25 = true := by
  decide +kernel

private theorem tollP715k18h18 : WorstPoint.hitToll policyP715k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP715k18h18_0 : entry false policyP715k18h18 18 18 254000 142786 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_1 : entry false policyP715k18h18 18 18 142786 115647 4 1514683 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_2 : entry false policyP715k18h18 18 18 115647 95843 4 1363479 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_3 : entry false policyP715k18h18 18 18 95843 83677 4 1241543 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_4 : entry false policyP715k18h18 18 18 83677 76513 4 1160281 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_5 : entry false policyP715k18h18 18 18 76513 71984 4 1109641 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_6 : entry false policyP715k18h18 18 18 71984 69075 4 1076395 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_7 : entry false policyP715k18h18 18 18 69075 67079 4 1054487 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_8 : entry false policyP715k18h18 18 18 67079 65750 4 1039187 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_9 : entry false policyP715k18h18 18 18 65750 64869 4 1028873 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_10 : entry false policyP715k18h18 18 18 64869 64304 4 1021977 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_11 : entry false policyP715k18h18 18 18 64304 63973 4 1017531 0 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_13 : entry false policyP715k18h18 18 18 63973 60164 5 1014917 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_14 : entry false policyP715k18h18 18 18 60164 57623 5 984337 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_15 : entry false policyP715k18h18 18 18 57623 56043 5 963393 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_16 : entry false policyP715k18h18 18 18 56043 55042 5 950139 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_17 : entry false policyP715k18h18 18 18 55042 54275 5 941643 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_18 : entry false policyP715k18h18 18 18 54275 53804 5 935081 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_19 : entry false policyP715k18h18 18 18 53804 53500 5 931029 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_20 : entry false policyP715k18h18 18 18 53500 53229 5 928405 0 68692 = true := by
  decide +kernel

private theorem partP715k18h18_22 : entry false policyP715k18h18 18 18 53229 50991 5 926059 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_23 : entry false policyP715k18h18 18 18 50991 49315 5 906449 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_24 : entry false policyP715k18h18 18 18 49315 47619 4 891480 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_25 : entry false policyP715k18h18 18 18 47619 44420 4 876072 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_26 : entry false policyP715k18h18 18 18 44420 38296 4 846244 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_27 : entry false policyP715k18h18 18 18 38296 26405 4 785976 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_28 : entry false policyP715k18h18 18 18 26405 2325 4 653186 0 34346 = true := by
  decide +kernel

private theorem partP715k18h18_29 : entry false policyP715k18h18 18 18 2325 0 2 196074 0 34346 = true := by
  decide +kernel

private theorem chainP715k18h18_27 : ChainAt false policyP715k18h18 18 18 38296 0 34346 :=
  ChainAt.cons partP715k18h18_27 (ChainAt.cons partP715k18h18_28 (ChainAt.endAt partP715k18h18_29))

private theorem partP715k18h18_30 : entry false policyP715k18h18 18 18 53229 52243 5 926059 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_31 : entry false policyP715k18h18 18 18 52243 51497 5 917471 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_32 : entry false policyP715k18h18 18 18 51497 50892 5 910921 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_33 : entry false policyP715k18h18 18 18 50892 50446 5 905573 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_34 : entry false policyP715k18h18 18 18 50446 50021 4 901608 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_35 : entry false policyP715k18h18 18 18 50021 49252 4 897816 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_36 : entry false policyP715k18h18 18 18 49252 47741 4 890912 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_37 : entry false policyP715k18h18 18 18 47741 44943 4 877190 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_38 : entry false policyP715k18h18 18 18 44943 39610 4 851192 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_39 : entry false policyP715k18h18 18 18 39610 29284 4 799292 34346 68692 = true := by
  decide +kernel

private theorem partP715k18h18_40 : entry false policyP715k18h18 18 18 29284 8131 4 687704 34346 68692 = true := by
  decide +kernel

private theorem chainP715k18h18_41 : ChainAt false policyP715k18h18 18 18 8131 34346 68692 :=
  ChainAt.close (by decide +kernel : min 68692 (Maple.exteriorCost 8131) < 34346)

private theorem chainP715k18h18_35 : ChainAt false policyP715k18h18 18 18 50021 34346 68692 :=
  ChainAt.cons partP715k18h18_35 (ChainAt.cons partP715k18h18_36 (ChainAt.cons partP715k18h18_37 (ChainAt.cons partP715k18h18_38 (ChainAt.cons partP715k18h18_39 (ChainAt.cons partP715k18h18_40 (chainP715k18h18_41))))))

private theorem chainP715k18h18_21 : ChainAt false policyP715k18h18 18 18 53229 0 68692 :=
  ChainAt.split (mid:=34346) (ChainAt.cons partP715k18h18_22 (ChainAt.cons partP715k18h18_23 (ChainAt.cons partP715k18h18_24 (ChainAt.cons partP715k18h18_25 (ChainAt.cons partP715k18h18_26 (chainP715k18h18_27)))))) (ChainAt.cons partP715k18h18_30 (ChainAt.cons partP715k18h18_31 (ChainAt.cons partP715k18h18_32 (ChainAt.cons partP715k18h18_33 (ChainAt.cons partP715k18h18_34 (chainP715k18h18_35))))))

private theorem chainP715k18h18_13 : ChainAt false policyP715k18h18 18 18 63973 0 68692 :=
  ChainAt.cons partP715k18h18_13 (ChainAt.cons partP715k18h18_14 (ChainAt.cons partP715k18h18_15 (ChainAt.cons partP715k18h18_16 (ChainAt.cons partP715k18h18_17 (ChainAt.cons partP715k18h18_18 (ChainAt.cons partP715k18h18_19 (ChainAt.cons partP715k18h18_20 (chainP715k18h18_21))))))))

private theorem partP715k18h18_42 : entry false policyP715k18h18 18 18 63973 62501 5 1014917 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_43 : entry false policyP715k18h18 18 18 62501 61388 5 1003209 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_44 : entry false policyP715k18h18 18 18 61388 60204 5 994267 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_45 : entry false policyP715k18h18 18 18 60204 59257 5 984663 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_46 : entry false policyP715k18h18 18 18 59257 58529 5 976913 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_47 : entry false policyP715k18h18 18 18 58529 57941 5 970913 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_48 : entry false policyP715k18h18 18 18 57941 57467 5 966039 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_49 : entry false policyP715k18h18 18 18 57467 57022 5 962093 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_50 : entry false policyP715k18h18 18 18 57022 56608 5 958373 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_51 : entry false policyP715k18h18 18 18 56608 56262 5 954899 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_52 : entry false policyP715k18h18 18 18 56262 55992 5 951987 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_53 : entry false policyP715k18h18 18 18 55992 55482 5 949707 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_54 : entry false policyP715k18h18 18 18 55482 55078 5 945387 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_55 : entry false policyP715k18h18 18 18 55078 54704 5 941951 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_56 : entry false policyP715k18h18 18 18 54704 54389 5 938757 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_57 : entry false policyP715k18h18 18 18 54389 54136 5 936059 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_58 : entry false policyP715k18h18 18 18 54136 53885 5 933887 68692 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_60 : entry false policyP715k18h18 18 18 53885 52233 5 931727 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_61 : entry false policyP715k18h18 18 18 52233 50812 5 917383 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_62 : entry false policyP715k18h18 18 18 50812 49604 5 904863 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_63 : entry false policyP715k18h18 18 18 49604 47345 4 894080 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_64 : entry false policyP715k18h18 18 18 47345 43017 4 873558 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_65 : entry false policyP715k18h18 18 18 43017 34519 4 832822 68692 91498 = true := by
  decide +kernel

private theorem partP715k18h18_66 : entry false policyP715k18h18 18 18 34519 15591 4 746372 68692 91498 = true := by
  decide +kernel

private theorem chainP715k18h18_67 : ChainAt false policyP715k18h18 18 18 15591 68692 91498 :=
  ChainAt.close (by decide +kernel : min 91498 (Maple.exteriorCost 15591) < 68692)

private theorem partP715k18h18_68 : entry false policyP715k18h18 18 18 53885 51230 5 931727 91498 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_69 : entry false policyP715k18h18 18 18 51230 48034 5 908563 91498 1000000 = true := by
  decide +kernel

private theorem partP715k18h18_70 : entry false policyP715k18h18 18 18 48034 41946 4 879868 91498 1000000 = true := by
  decide +kernel

private theorem chainP715k18h18_71 : ChainAt false policyP715k18h18 18 18 41946 91498 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 41946) < 91498)

private theorem chainP715k18h18_59 : ChainAt false policyP715k18h18 18 18 53885 68692 1000000 :=
  ChainAt.split (mid:=91498) (ChainAt.cons partP715k18h18_60 (ChainAt.cons partP715k18h18_61 (ChainAt.cons partP715k18h18_62 (ChainAt.cons partP715k18h18_63 (ChainAt.cons partP715k18h18_64 (ChainAt.cons partP715k18h18_65 (ChainAt.cons partP715k18h18_66 (chainP715k18h18_67)))))))) (ChainAt.cons partP715k18h18_68 (ChainAt.cons partP715k18h18_69 (ChainAt.cons partP715k18h18_70 (chainP715k18h18_71))))

private theorem chainP715k18h18_56 : ChainAt false policyP715k18h18 18 18 54704 68692 1000000 :=
  ChainAt.cons partP715k18h18_56 (ChainAt.cons partP715k18h18_57 (ChainAt.cons partP715k18h18_58 (chainP715k18h18_59)))

private theorem chainP715k18h18_42 : ChainAt false policyP715k18h18 18 18 63973 68692 1000000 :=
  ChainAt.cons partP715k18h18_42 (ChainAt.cons partP715k18h18_43 (ChainAt.cons partP715k18h18_44 (ChainAt.cons partP715k18h18_45 (ChainAt.cons partP715k18h18_46 (ChainAt.cons partP715k18h18_47 (ChainAt.cons partP715k18h18_48 (ChainAt.cons partP715k18h18_49 (ChainAt.cons partP715k18h18_50 (ChainAt.cons partP715k18h18_51 (ChainAt.cons partP715k18h18_52 (ChainAt.cons partP715k18h18_53 (ChainAt.cons partP715k18h18_54 (ChainAt.cons partP715k18h18_55 (chainP715k18h18_56))))))))))))))

private theorem chainP715k18h18_12 : ChainAt false policyP715k18h18 18 18 63973 0 1000000 :=
  ChainAt.split (mid:=68692) (chainP715k18h18_13) (chainP715k18h18_42)

private theorem coverP715k18h18 : Covers false policyP715k18h18 18 18 :=
  ChainAt.cons partP715k18h18_0 (ChainAt.cons partP715k18h18_1 (ChainAt.cons partP715k18h18_2 (ChainAt.cons partP715k18h18_3 (ChainAt.cons partP715k18h18_4 (ChainAt.cons partP715k18h18_5 (ChainAt.cons partP715k18h18_6 (ChainAt.cons partP715k18h18_7 (ChainAt.cons partP715k18h18_8 (ChainAt.cons partP715k18h18_9 (ChainAt.cons partP715k18h18_10 (ChainAt.cons partP715k18h18_11 (chainP715k18h18_12))))))))))))

theorem rangeP715k18h18 : Section false 715 739 18 18 :=
  section_of (p:=8911) (u:=97333) (P:=38701) coverP715k18h18 tollP715k18h18 gainP715k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
