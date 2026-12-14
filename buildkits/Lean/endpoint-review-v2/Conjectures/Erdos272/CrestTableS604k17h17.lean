module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 604 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS604k17h17 : Mid.Policy := ⟨604, 631, 8, 5, 10257, 100787, false⟩

private theorem gainS604k17h17 : WorstPoint.Gram.checkGain true 17 42523 604 28 = true := by
  decide +kernel

private theorem tollS604k17h17 : WorstPoint.crestToll policyS604k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS604k17h17_0 : entry true policyS604k17h17 17 17 254000 158489 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_1 : entry true policyS604k17h17 17 17 158489 137752 4 1595939 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_2 : entry true policyS604k17h17 17 17 137752 127386 4 1488111 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_3 : entry true policyS604k17h17 17 17 127386 122038 4 1431159 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_4 : entry true policyS604k17h17 17 17 122038 113489 4 1400869 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_5 : entry true policyS604k17h17 17 17 113489 106733 4 1351037 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_6 : entry true policyS604k17h17 17 17 106733 102302 4 1310313 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_7 : entry true policyS604k17h17 17 17 102302 99568 4 1282899 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_8 : entry true policyS604k17h17 17 17 99568 97695 4 1265687 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_9 : entry true policyS604k17h17 17 17 97695 96574 4 1253759 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_10 : entry true policyS604k17h17 17 17 96574 95969 4 1246567 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_11 : entry true policyS604k17h17 17 17 95969 95616 4 1242667 0 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_13 : entry true policyS604k17h17 17 17 95616 89416 5 1240385 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_14 : entry true policyS604k17h17 17 17 89416 85398 5 1199613 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_15 : entry true policyS604k17h17 17 17 85398 82897 5 1172429 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_16 : entry true policyS604k17h17 17 17 82897 81418 5 1155185 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_17 : entry true policyS604k17h17 17 17 81418 80613 5 1144865 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_18 : entry true policyS604k17h17 17 17 80613 79974 5 1139209 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_19 : entry true policyS604k17h17 17 17 79974 79620 5 1134699 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_20 : entry true policyS604k17h17 17 17 79620 79380 5 1132193 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_21 : entry true policyS604k17h17 17 17 79380 78992 5 1130491 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_22 : entry true policyS604k17h17 17 17 78992 78762 5 1127733 0 107083 = true := by
  decide +kernel

private theorem partS604k17h17_24 : entry true policyS604k17h17 17 17 78762 75402 5 1126095 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_25 : entry true policyS604k17h17 17 17 75402 73389 5 1101889 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_26 : entry true policyS604k17h17 17 17 73389 72149 5 1087129 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_27 : entry true policyS604k17h17 17 17 72149 71201 5 1077935 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_28 : entry true policyS604k17h17 17 17 71201 69975 4 776313847164 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_29 : entry true policyS604k17h17 17 17 69975 68324 4 781509843130 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_30 : entry true policyS604k17h17 17 17 68324 66138 4 788529837594 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_31 : entry true policyS604k17h17 17 17 66138 63146 4 797863830066 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_32 : entry true policyS604k17h17 17 17 63146 59118 4 810715819380 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_33 : entry true policyS604k17h17 17 17 59118 53690 4 828161804238 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_34 : entry true policyS604k17h17 17 17 53690 46276 4 851933782288 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_35 : entry true policyS604k17h17 17 17 46276 34050 4 863986 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_36 : entry true policyS604k17h17 17 17 34050 12973 4 741616 0 53541 = true := by
  decide +kernel

private theorem partS604k17h17_37 : entry true policyS604k17h17 17 17 12973 0 2 459108 0 53541 = true := by
  decide +kernel

private theorem chainS604k17h17_27 : ChainAt true policyS604k17h17 17 17 72149 0 53541 :=
  ChainAt.cons partS604k17h17_27 (ChainAt.cons partS604k17h17_28 (ChainAt.cons partS604k17h17_29 (ChainAt.cons partS604k17h17_30 (ChainAt.cons partS604k17h17_31 (ChainAt.cons partS604k17h17_32 (ChainAt.cons partS604k17h17_33 (ChainAt.cons partS604k17h17_34 (ChainAt.cons partS604k17h17_35 (ChainAt.cons partS604k17h17_36 (ChainAt.endAt partS604k17h17_37))))))))))

private theorem partS604k17h17_38 : entry true policyS604k17h17 17 17 78762 75780 5 1028925 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_39 : entry true policyS604k17h17 17 17 75780 73796 5 1002569 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_40 : entry true policyS604k17h17 17 17 73796 72487 5 984593 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_41 : entry true policyS604k17h17 17 17 72487 71652 5 972529 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_42 : entry true policyS604k17h17 17 17 71652 70873 5 964743 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_43 : entry true policyS604k17h17 17 17 70873 70287 5 957415 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_44 : entry true policyS604k17h17 17 17 70287 69909 5 951861 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_45 : entry true policyS604k17h17 17 17 69909 69674 5 948259 53541 107083 = true := by
  decide +kernel

private theorem partS604k17h17_47 : entry true policyS604k17h17 17 17 69674 66841 4 579517525526 53541 80312 = true := by
  decide +kernel

private theorem partS604k17h17_48 : entry true policyS604k17h17 17 17 66841 62922 4 591209509634 53541 80312 = true := by
  decide +kernel

private theorem partS604k17h17_49 : entry true policyS604k17h17 17 17 62922 57429 4 607499486134 53541 80312 = true := by
  decide +kernel

private theorem partS604k17h17_50 : entry true policyS604k17h17 17 17 57429 49786 4 630569449682 53541 80312 = true := by
  decide +kernel

private theorem partS604k17h17_51 : entry true policyS604k17h17 17 17 49786 38996 4 663143389944 53541 80312 = true := by
  decide +kernel

private theorem partS604k17h17_52 : entry true policyS604k17h17 17 17 38996 20267 4 565648 53541 80312 = true := by
  decide +kernel

private theorem chainS604k17h17_53 : ChainAt true policyS604k17h17 17 17 20267 53541 80312 :=
  ChainAt.close (by decide +kernel : min 80312 (Maple.exteriorCost 20267) < 53541)

private theorem partS604k17h17_54 : entry true policyS604k17h17 17 17 69674 66951 5 869889 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_55 : entry true policyS604k17h17 17 17 66951 64946 5 838317 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_56 : entry true policyS604k17h17 17 17 64946 62551 4 499055313142 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_57 : entry true policyS604k17h17 17 17 62551 59131 4 508887292796 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_58 : entry true policyS604k17h17 17 17 59131 54263 4 523015261082 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_59 : entry true policyS604k17h17 17 17 54263 46463 4 665644 80312 107083 = true := by
  decide +kernel

private theorem partS604k17h17_60 : entry true policyS604k17h17 17 17 46463 31580 4 520102 80312 107083 = true := by
  decide +kernel

private theorem chainS604k17h17_61 : ChainAt true policyS604k17h17 17 17 31580 80312 107083 :=
  ChainAt.close (by decide +kernel : min 107083 (Maple.exteriorCost 31580) < 80312)

private theorem chainS604k17h17_46 : ChainAt true policyS604k17h17 17 17 69674 53541 107083 :=
  ChainAt.split (mid:=80312) (ChainAt.cons partS604k17h17_47 (ChainAt.cons partS604k17h17_48 (ChainAt.cons partS604k17h17_49 (ChainAt.cons partS604k17h17_50 (ChainAt.cons partS604k17h17_51 (ChainAt.cons partS604k17h17_52 (chainS604k17h17_53))))))) (ChainAt.cons partS604k17h17_54 (ChainAt.cons partS604k17h17_55 (ChainAt.cons partS604k17h17_56 (ChainAt.cons partS604k17h17_57 (ChainAt.cons partS604k17h17_58 (ChainAt.cons partS604k17h17_59 (ChainAt.cons partS604k17h17_60 (chainS604k17h17_61))))))))

private theorem chainS604k17h17_41 : ChainAt true policyS604k17h17 17 17 72487 53541 107083 :=
  ChainAt.cons partS604k17h17_41 (ChainAt.cons partS604k17h17_42 (ChainAt.cons partS604k17h17_43 (ChainAt.cons partS604k17h17_44 (ChainAt.cons partS604k17h17_45 (chainS604k17h17_46)))))

private theorem chainS604k17h17_23 : ChainAt true policyS604k17h17 17 17 78762 0 107083 :=
  ChainAt.split (mid:=53541) (ChainAt.cons partS604k17h17_24 (ChainAt.cons partS604k17h17_25 (ChainAt.cons partS604k17h17_26 (chainS604k17h17_27)))) (ChainAt.cons partS604k17h17_38 (ChainAt.cons partS604k17h17_39 (ChainAt.cons partS604k17h17_40 (chainS604k17h17_41))))

private theorem chainS604k17h17_13 : ChainAt true policyS604k17h17 17 17 95616 0 107083 :=
  ChainAt.cons partS604k17h17_13 (ChainAt.cons partS604k17h17_14 (ChainAt.cons partS604k17h17_15 (ChainAt.cons partS604k17h17_16 (ChainAt.cons partS604k17h17_17 (ChainAt.cons partS604k17h17_18 (ChainAt.cons partS604k17h17_19 (ChainAt.cons partS604k17h17_20 (ChainAt.cons partS604k17h17_21 (ChainAt.cons partS604k17h17_22 (chainS604k17h17_23))))))))))

private theorem partS604k17h17_62 : entry true policyS604k17h17 17 17 95616 90118 5 1065651 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_63 : entry true policyS604k17h17 17 17 90118 85254 5 1012091 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_64 : entry true policyS604k17h17 17 17 85254 80787 5 961497 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_65 : entry true policyS604k17h17 17 17 80787 76809 5 911793 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_66 : entry true policyS604k17h17 17 17 76809 72981 5 864321 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_67 : entry true policyS604k17h17 17 17 72981 69346 5 815089 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_68 : entry true policyS604k17h17 17 17 69346 65667 5 764249 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_69 : entry true policyS604k17h17 17 17 65667 61795 5 707449 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_70 : entry true policyS604k17h17 17 17 61795 57426 5 639487 107083 1000000 = true := by
  decide +kernel

private theorem partS604k17h17_71 : entry true policyS604k17h17 17 17 57426 48449 5 389232935572 107083 1000000 = true := by
  decide +kernel

private theorem chainS604k17h17_72 : ChainAt true policyS604k17h17 17 17 48449 107083 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 48449) < 107083)

private theorem chainS604k17h17_62 : ChainAt true policyS604k17h17 17 17 95616 107083 1000000 :=
  ChainAt.cons partS604k17h17_62 (ChainAt.cons partS604k17h17_63 (ChainAt.cons partS604k17h17_64 (ChainAt.cons partS604k17h17_65 (ChainAt.cons partS604k17h17_66 (ChainAt.cons partS604k17h17_67 (ChainAt.cons partS604k17h17_68 (ChainAt.cons partS604k17h17_69 (ChainAt.cons partS604k17h17_70 (ChainAt.cons partS604k17h17_71 (chainS604k17h17_72))))))))))

private theorem chainS604k17h17_12 : ChainAt true policyS604k17h17 17 17 95616 0 1000000 :=
  ChainAt.split (mid:=107083) (chainS604k17h17_13) (chainS604k17h17_62)

private theorem coverS604k17h17 : Covers true policyS604k17h17 17 17 :=
  ChainAt.cons partS604k17h17_0 (ChainAt.cons partS604k17h17_1 (ChainAt.cons partS604k17h17_2 (ChainAt.cons partS604k17h17_3 (ChainAt.cons partS604k17h17_4 (ChainAt.cons partS604k17h17_5 (ChainAt.cons partS604k17h17_6 (ChainAt.cons partS604k17h17_7 (ChainAt.cons partS604k17h17_8 (ChainAt.cons partS604k17h17_9 (ChainAt.cons partS604k17h17_10 (ChainAt.cons partS604k17h17_11 (chainS604k17h17_12))))))))))))

theorem rangeS604k17h17 : Section true 604 631 17 17 :=
  section_of (p:=10257) (u:=100787) (P:=42523) coverS604k17h17 tollS604k17h17 gainS604k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
