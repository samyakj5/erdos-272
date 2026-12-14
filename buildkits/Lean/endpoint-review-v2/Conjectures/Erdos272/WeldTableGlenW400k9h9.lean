module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 400 to 449, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyGlenW400k9h9 : Mid.Policy := ⟨400, 449, 18, 9, 10259, 90816, false⟩

private theorem gainGlenW400k9h9 : WorstPoint.Gram.checkGain false 9 13850 400 50 = true := by
  decide +kernel

private theorem tollGlenW400k9h9 : WorstPoint.crestToll policyGlenW400k9h9 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partGlenW400k9h9_0 : entry false policyGlenW400k9h9 9 9 254000 114184 1 1 0 1000000 = true := by
  decide +kernel

private theorem partGlenW400k9h9_2 : entry false policyGlenW400k9h9 9 9 114184 111460 2 1356647 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_3 : entry false policyGlenW400k9h9 9 9 111460 109233 2 1340427 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_4 : entry false policyGlenW400k9h9 9 9 109233 106563 2 1327019 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_5 : entry false policyGlenW400k9h9 9 9 106563 103220 2 1310761 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_6 : entry false policyGlenW400k9h9 9 9 103220 100017 2 1290117 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_7 : entry false policyGlenW400k9h9 9 9 100017 96827 2 1270021 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_8 : entry false policyGlenW400k9h9 9 9 96827 93440 2 1249683 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_9 : entry false policyGlenW400k9h9 9 9 93440 90362 2 1227721 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_10 : entry false policyGlenW400k9h9 9 9 90362 87641 2 1207413 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_11 : entry false policyGlenW400k9h9 9 9 87641 84786 2 1189171 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_12 : entry false policyGlenW400k9h9 9 9 84786 82296 2 1169723 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_13 : entry false policyGlenW400k9h9 9 9 82296 80160 2 1152493 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_14 : entry false policyGlenW400k9h9 9 9 80160 77770 2 1137503 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_15 : entry false policyGlenW400k9h9 9 9 77770 76196 2 1120493 0 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_17 : entry false policyGlenW400k9h9 9 9 76196 67939 2 1109147 0 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_18 : entry false policyGlenW400k9h9 9 9 67939 61562 2 1047607 0 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_19 : entry false policyGlenW400k9h9 9 9 61562 57314 2 997469 0 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_20 : entry false policyGlenW400k9h9 9 9 57314 54680 2 962615 0 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_21 : entry false policyGlenW400k9h9 9 9 54680 53005 2 940353 0 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_23 : entry false policyGlenW400k9h9 9 9 53005 48988 2 925915 0 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_24 : entry false policyGlenW400k9h9 9 9 48988 46409 2 890331 0 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_25 : entry false policyGlenW400k9h9 9 9 46409 44793 2 866711 0 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_27 : entry false policyGlenW400k9h9 9 9 44793 42428 2 851577 0 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_28 : entry false policyGlenW400k9h9 9 9 42428 40935 2 828925 0 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_30 : entry false policyGlenW400k9h9 9 9 40935 38987 3 814297 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_31 : entry false policyGlenW400k9h9 9 9 38987 36331 3 794807 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_32 : entry false policyGlenW400k9h9 9 9 36331 33074 3 767429 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_33 : entry false policyGlenW400k9h9 9 9 33074 28809 3 732453 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_34 : entry false policyGlenW400k9h9 9 9 28809 23576 3 683931 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_35 : entry false policyGlenW400k9h9 9 9 23576 17063 3 619181 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_36 : entry false policyGlenW400k9h9 9 9 17063 10351 3 527503 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_37 : entry false policyGlenW400k9h9 9 9 10351 4447 3 411961 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_38 : entry false policyGlenW400k9h9 9 9 4447 0 3 271745 0 8216 = true := by
  decide +kernel

private theorem partGlenW400k9h9_39 : entry false policyGlenW400k9h9 9 9 40935 38199 3 789225 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_40 : entry false policyGlenW400k9h9 9 9 38199 34752 3 760167 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_41 : entry false policyGlenW400k9h9 9 9 34752 30300 3 721843 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_42 : entry false policyGlenW400k9h9 9 9 30300 24597 3 669001 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_43 : entry false policyGlenW400k9h9 9 9 24597 17759 3 594229 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_44 : entry false policyGlenW400k9h9 9 9 17759 10348 3 489073 8216 16433 = true := by
  decide +kernel

private theorem partGlenW400k9h9_45 : entry false policyGlenW400k9h9 9 9 10348 3587 3 337835 8216 16433 = true := by
  decide +kernel

private theorem chainGlenW400k9h9_46 : ChainAt false policyGlenW400k9h9 9 9 3587 8216 16433 :=
  ChainAt.close (by decide +kernel : min 16433 (Maple.exteriorCost 3587) < 8216)

private theorem chainGlenW400k9h9_29 : ChainAt false policyGlenW400k9h9 9 9 40935 0 16433 :=
  ChainAt.split (mid:=8216) (ChainAt.cons partGlenW400k9h9_30 (ChainAt.cons partGlenW400k9h9_31 (ChainAt.cons partGlenW400k9h9_32 (ChainAt.cons partGlenW400k9h9_33 (ChainAt.cons partGlenW400k9h9_34 (ChainAt.cons partGlenW400k9h9_35 (ChainAt.cons partGlenW400k9h9_36 (ChainAt.cons partGlenW400k9h9_37 (ChainAt.endAt partGlenW400k9h9_38))))))))) (ChainAt.cons partGlenW400k9h9_39 (ChainAt.cons partGlenW400k9h9_40 (ChainAt.cons partGlenW400k9h9_41 (ChainAt.cons partGlenW400k9h9_42 (ChainAt.cons partGlenW400k9h9_43 (ChainAt.cons partGlenW400k9h9_44 (ChainAt.cons partGlenW400k9h9_45 (chainGlenW400k9h9_46))))))))

private theorem chainGlenW400k9h9_27 : ChainAt false policyGlenW400k9h9 9 9 44793 0 16433 :=
  ChainAt.cons partGlenW400k9h9_27 (ChainAt.cons partGlenW400k9h9_28 (chainGlenW400k9h9_29))

private theorem partGlenW400k9h9_47 : entry false policyGlenW400k9h9 9 9 44793 41989 3 803573 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_48 : entry false policyGlenW400k9h9 9 9 41989 38357 3 773695 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_49 : entry false policyGlenW400k9h9 9 9 38357 33360 3 733087 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_50 : entry false policyGlenW400k9h9 9 9 33360 27193 3 672987 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_51 : entry false policyGlenW400k9h9 9 9 27193 19586 3 589869 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_52 : entry false policyGlenW400k9h9 9 9 19586 10836 3 465643 16433 32867 = true := by
  decide +kernel

private theorem partGlenW400k9h9_53 : entry false policyGlenW400k9h9 9 9 10836 641 3 245213 16433 32867 = true := by
  decide +kernel

private theorem chainGlenW400k9h9_54 : ChainAt false policyGlenW400k9h9 9 9 641 16433 32867 :=
  ChainAt.close (by decide +kernel : min 32867 (Maple.exteriorCost 641) < 16433)

private theorem chainGlenW400k9h9_47 : ChainAt false policyGlenW400k9h9 9 9 44793 16433 32867 :=
  ChainAt.cons partGlenW400k9h9_47 (ChainAt.cons partGlenW400k9h9_48 (ChainAt.cons partGlenW400k9h9_49 (ChainAt.cons partGlenW400k9h9_50 (ChainAt.cons partGlenW400k9h9_51 (ChainAt.cons partGlenW400k9h9_52 (ChainAt.cons partGlenW400k9h9_53 (chainGlenW400k9h9_54)))))))

private theorem chainGlenW400k9h9_26 : ChainAt false policyGlenW400k9h9 9 9 44793 0 32867 :=
  ChainAt.split (mid:=16433) (chainGlenW400k9h9_27) (chainGlenW400k9h9_47)

private theorem partGlenW400k9h9_55 : entry false policyGlenW400k9h9 9 9 53005 47980 2 838503 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_56 : entry false policyGlenW400k9h9 9 9 47980 44882 2 784223 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_57 : entry false policyGlenW400k9h9 9 9 44882 42348 3 748599 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_58 : entry false policyGlenW400k9h9 9 9 42348 38767 3 718001 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_59 : entry false policyGlenW400k9h9 9 9 38767 34091 3 672115 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_60 : entry false policyGlenW400k9h9 9 9 34091 28353 3 606311 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_61 : entry false policyGlenW400k9h9 9 9 28353 19963 3 512361 32867 65734 = true := by
  decide +kernel

private theorem partGlenW400k9h9_62 : entry false policyGlenW400k9h9 9 9 19963 6676 3 317299 32867 65734 = true := by
  decide +kernel

private theorem chainGlenW400k9h9_63 : ChainAt false policyGlenW400k9h9 9 9 6676 32867 65734 :=
  ChainAt.close (by decide +kernel : min 65734 (Maple.exteriorCost 6676) < 32867)

private theorem chainGlenW400k9h9_59 : ChainAt false policyGlenW400k9h9 9 9 38767 32867 65734 :=
  ChainAt.cons partGlenW400k9h9_59 (ChainAt.cons partGlenW400k9h9_60 (ChainAt.cons partGlenW400k9h9_61 (ChainAt.cons partGlenW400k9h9_62 (chainGlenW400k9h9_63))))

private theorem chainGlenW400k9h9_22 : ChainAt false policyGlenW400k9h9 9 9 53005 0 65734 :=
  ChainAt.split (mid:=32867) (ChainAt.cons partGlenW400k9h9_23 (ChainAt.cons partGlenW400k9h9_24 (ChainAt.cons partGlenW400k9h9_25 (chainGlenW400k9h9_26)))) (ChainAt.cons partGlenW400k9h9_55 (ChainAt.cons partGlenW400k9h9_56 (ChainAt.cons partGlenW400k9h9_57 (ChainAt.cons partGlenW400k9h9_58 (chainGlenW400k9h9_59)))))

private theorem partGlenW400k9h9_64 : entry false policyGlenW400k9h9 9 9 76196 67599 2 979409 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_65 : entry false policyGlenW400k9h9 9 9 67599 61321 2 893435 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_66 : entry false policyGlenW400k9h9 9 9 61321 56985 2 823891 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_67 : entry false policyGlenW400k9h9 9 9 56985 52980 2 771429 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_68 : entry false policyGlenW400k9h9 9 9 52980 49515 2 718785 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_69 : entry false policyGlenW400k9h9 9 9 49515 44798 3 669059 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_70 : entry false policyGlenW400k9h9 9 9 44798 36445 3 592737 65734 131468 = true := by
  decide +kernel

private theorem partGlenW400k9h9_71 : entry false policyGlenW400k9h9 9 9 36445 20155 3 409475 65734 131468 = true := by
  decide +kernel

private theorem chainGlenW400k9h9_72 : ChainAt false policyGlenW400k9h9 9 9 20155 65734 131468 :=
  ChainAt.close (by decide +kernel : min 131468 (Maple.exteriorCost 20155) < 65734)

private theorem chainGlenW400k9h9_16 : ChainAt false policyGlenW400k9h9 9 9 76196 0 131468 :=
  ChainAt.split (mid:=65734) (ChainAt.cons partGlenW400k9h9_17 (ChainAt.cons partGlenW400k9h9_18 (ChainAt.cons partGlenW400k9h9_19 (ChainAt.cons partGlenW400k9h9_20 (ChainAt.cons partGlenW400k9h9_21 (chainGlenW400k9h9_22)))))) (ChainAt.cons partGlenW400k9h9_64 (ChainAt.cons partGlenW400k9h9_65 (ChainAt.cons partGlenW400k9h9_66 (ChainAt.cons partGlenW400k9h9_67 (ChainAt.cons partGlenW400k9h9_68 (ChainAt.cons partGlenW400k9h9_69 (ChainAt.cons partGlenW400k9h9_70 (ChainAt.cons partGlenW400k9h9_71 (chainGlenW400k9h9_72)))))))))

private theorem chainGlenW400k9h9_13 : ChainAt false policyGlenW400k9h9 9 9 82296 0 131468 :=
  ChainAt.cons partGlenW400k9h9_13 (ChainAt.cons partGlenW400k9h9_14 (ChainAt.cons partGlenW400k9h9_15 (chainGlenW400k9h9_16)))

private theorem partGlenW400k9h9_73 : entry false policyGlenW400k9h9 9 9 114184 106693 2 1186815 131468 1000000 = true := by
  decide +kernel

private theorem partGlenW400k9h9_74 : entry false policyGlenW400k9h9 9 9 106693 96515 2 1119101 131468 1000000 = true := by
  decide +kernel

private theorem partGlenW400k9h9_75 : entry false policyGlenW400k9h9 9 9 96515 84521 2 1017359 131468 1000000 = true := by
  decide +kernel

private theorem partGlenW400k9h9_76 : entry false policyGlenW400k9h9 9 9 84521 71161 2 875991 131468 1000000 = true := by
  decide +kernel

private theorem partGlenW400k9h9_77 : entry false policyGlenW400k9h9 9 9 71161 56050 2 662865 131468 1000000 = true := by
  decide +kernel

private theorem chainGlenW400k9h9_78 : ChainAt false policyGlenW400k9h9 9 9 56050 131468 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56050) < 131468)

private theorem chainGlenW400k9h9_1 : ChainAt false policyGlenW400k9h9 9 9 114184 0 1000000 :=
  ChainAt.split (mid:=131468) (ChainAt.cons partGlenW400k9h9_2 (ChainAt.cons partGlenW400k9h9_3 (ChainAt.cons partGlenW400k9h9_4 (ChainAt.cons partGlenW400k9h9_5 (ChainAt.cons partGlenW400k9h9_6 (ChainAt.cons partGlenW400k9h9_7 (ChainAt.cons partGlenW400k9h9_8 (ChainAt.cons partGlenW400k9h9_9 (ChainAt.cons partGlenW400k9h9_10 (ChainAt.cons partGlenW400k9h9_11 (ChainAt.cons partGlenW400k9h9_12 (chainGlenW400k9h9_13)))))))))))) (ChainAt.cons partGlenW400k9h9_73 (ChainAt.cons partGlenW400k9h9_74 (ChainAt.cons partGlenW400k9h9_75 (ChainAt.cons partGlenW400k9h9_76 (ChainAt.cons partGlenW400k9h9_77 (chainGlenW400k9h9_78))))))

private theorem coverGlenW400k9h9 : Covers false policyGlenW400k9h9 9 9 :=
  ChainAt.cons partGlenW400k9h9_0 (chainGlenW400k9h9_1)

theorem rangeGlenW400k9h9 : Section false 400 449 9 9 :=
  section_of (N:=400) (M:=449) (k:=9) (H:=9) (p:=10259) (u:=90816) (P:=13850) coverGlenW400k9h9 tollGlenW400k9h9 gainGlenW400k9h9
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
