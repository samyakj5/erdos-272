module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 604 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS604k16h16 : Mid.Policy := ⟨604, 631, 8, 5, 10027, 99671, false⟩

private theorem gainS604k16h16 : WorstPoint.Gram.checkGain true 16 39707 604 28 = true := by
  decide +kernel

private theorem tollS604k16h16 : WorstPoint.crestToll policyS604k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS604k16h16_0 : entry true policyS604k16h16 16 16 254000 153592 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_1 : entry true policyS604k16h16 16 16 153592 130074 4 1571145 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_2 : entry true policyS604k16h16 16 16 130074 117151 4 1446143 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_3 : entry true policyS604k16h16 16 16 117151 102935 4 1372605 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_4 : entry true policyS604k16h16 16 16 102935 92669 4 1286851 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_5 : entry true policyS604k16h16 16 16 92669 85768 4 1221175 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_6 : entry true policyS604k16h16 16 16 85768 81043 4 1174959 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_7 : entry true policyS604k16h16 16 16 81043 78091 4 1142235 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_8 : entry true policyS604k16h16 16 16 78091 75852 4 1121303 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_9 : entry true policyS604k16h16 16 16 75852 74478 4 1105161 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_10 : entry true policyS604k16h16 16 16 74478 73502 4 1095139 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_11 : entry true policyS604k16h16 16 16 73502 72914 4 1087963 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_12 : entry true policyS604k16h16 16 16 72914 72510 4 1083615 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_13 : entry true policyS604k16h16 16 16 72510 72275 4 1080619 0 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_15 : entry true policyS604k16h16 16 16 72275 67732 4 1078873 0 78426 = true := by
  decide +kernel

private theorem partS604k16h16_16 : entry true policyS604k16h16 16 16 67732 65349 4 1044527 0 78426 = true := by
  decide +kernel

private theorem partS604k16h16_17 : entry true policyS604k16h16 16 16 65349 64126 4 1026051 0 78426 = true := by
  decide +kernel

private theorem partS604k16h16_18 : entry true policyS604k16h16 16 16 64126 63415 4 1016437 0 78426 = true := by
  decide +kernel

private theorem partS604k16h16_19 : entry true policyS604k16h16 16 16 63415 63025 4 1010805 0 78426 = true := by
  decide +kernel

private theorem partS604k16h16_21 : entry true policyS604k16h16 16 16 63025 60579 4 1007703 0 39213 = true := by
  decide +kernel

private theorem partS604k16h16_22 : entry true policyS604k16h16 16 16 60579 59249 4 988025 0 39213 = true := by
  decide +kernel

private theorem partS604k16h16_23 : entry true policyS604k16h16 16 16 59249 58440 4 977157 0 39213 = true := by
  decide +kernel

private theorem partS604k16h16_24 : entry true policyS604k16h16 16 16 58440 58008 4 970487 0 39213 = true := by
  decide +kernel

private theorem partS604k16h16_25 : entry true policyS604k16h16 16 16 58008 57786 4 966907 0 39213 = true := by
  decide +kernel

private theorem partS604k16h16_27 : entry true policyS604k16h16 16 16 57786 53865 4 837985803044 0 19606 = true := by
  decide +kernel

private theorem partS604k16h16_28 : entry true policyS604k16h16 16 16 53865 47662 4 855221787084 0 19606 = true := by
  decide +kernel

private theorem partS604k16h16_29 : entry true policyS604k16h16 16 16 47662 37762 4 882825759600 0 19606 = true := by
  decide +kernel

private theorem partS604k16h16_30 : entry true policyS604k16h16 16 16 37762 21668 4 927791708598 0 19606 = true := by
  decide +kernel

private theorem partS604k16h16_31 : entry true policyS604k16h16 16 16 21668 0 3 592314 0 19606 = true := by
  decide +kernel

private theorem chainS604k16h16_27 : ChainAt true policyS604k16h16 16 16 57786 0 19606 :=
  ChainAt.cons partS604k16h16_27 (ChainAt.cons partS604k16h16_28 (ChainAt.cons partS604k16h16_29 (ChainAt.cons partS604k16h16_30 (ChainAt.endAt partS604k16h16_31))))

private theorem partS604k16h16_32 : entry true policyS604k16h16 16 16 57786 55062 4 762263682062 19606 39213 = true := by
  decide +kernel

private theorem partS604k16h16_33 : entry true policyS604k16h16 16 16 55062 50824 4 774067668658 19606 39213 = true := by
  decide +kernel

private theorem partS604k16h16_34 : entry true policyS604k16h16 16 16 50824 44070 4 792583646400 19606 39213 = true := by
  decide +kernel

private theorem partS604k16h16_35 : entry true policyS604k16h16 16 16 44070 33285 4 822487606700 19606 39213 = true := by
  decide +kernel

private theorem partS604k16h16_36 : entry true policyS604k16h16 16 16 33285 15516 4 871301528230 19606 39213 = true := by
  decide +kernel

private theorem partS604k16h16_37 : entry true policyS604k16h16 16 16 15516 0 2 347592 19606 39213 = true := by
  decide +kernel

private theorem chainS604k16h16_32 : ChainAt true policyS604k16h16 16 16 57786 19606 39213 :=
  ChainAt.cons partS604k16h16_32 (ChainAt.cons partS604k16h16_33 (ChainAt.cons partS604k16h16_34 (ChainAt.cons partS604k16h16_35 (ChainAt.cons partS604k16h16_36 (ChainAt.endAt partS604k16h16_37)))))

private theorem chainS604k16h16_26 : ChainAt true policyS604k16h16 16 16 57786 0 39213 :=
  ChainAt.split (mid:=19606) (chainS604k16h16_27) (chainS604k16h16_32)

private theorem partS604k16h16_38 : entry true policyS604k16h16 16 16 63025 60906 4 919103 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_39 : entry true policyS604k16h16 16 16 60906 59741 4 898603 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_40 : entry true policyS604k16h16 16 16 59741 59079 4 887111 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_41 : entry true policyS604k16h16 16 16 59079 58562 4 880505 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_42 : entry true policyS604k16h16 16 16 58562 58223 5 875309 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_43 : entry true policyS604k16h16 16 16 58223 57966 5 871883 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_44 : entry true policyS604k16h16 16 16 57966 57702 5 869277 39213 78426 = true := by
  decide +kernel

private theorem partS604k16h16_46 : entry true policyS604k16h16 16 16 57702 56063 4 687641554228 39213 58819 = true := by
  decide +kernel

private theorem partS604k16h16_47 : entry true policyS604k16h16 16 16 56063 53489 4 694649544344 39213 58819 = true := by
  decide +kernel

private theorem partS604k16h16_48 : entry true policyS604k16h16 16 16 53489 49424 4 705709528098 39213 58819 = true := by
  decide +kernel

private theorem partS604k16h16_49 : entry true policyS604k16h16 16 16 49424 42989 4 723309500392 39213 58819 = true := by
  decide +kernel

private theorem partS604k16h16_50 : entry true policyS604k16h16 16 16 42989 32526 4 751523450120 39213 58819 = true := by
  decide +kernel

private theorem partS604k16h16_51 : entry true policyS604k16h16 16 16 32526 13403 4 543308 39213 58819 = true := by
  decide +kernel

private theorem chainS604k16h16_52 : ChainAt true policyS604k16h16 16 16 13403 39213 58819 :=
  ChainAt.close (by decide +kernel : min 58819 (Maple.exteriorCost 13403) < 39213)

private theorem partS604k16h16_53 : entry true policyS604k16h16 16 16 57702 55032 5 804171 58819 78426 = true := by
  decide +kernel

private theorem partS604k16h16_54 : entry true policyS604k16h16 16 16 55032 52749 4 624679396826 58819 78426 = true := by
  decide +kernel

private theorem partS604k16h16_55 : entry true policyS604k16h16 16 16 52749 49028 4 634393377852 58819 78426 = true := by
  decide +kernel

private theorem partS604k16h16_56 : entry true policyS604k16h16 16 16 49028 43015 4 650333343962 58819 78426 = true := by
  decide +kernel

private theorem partS604k16h16_57 : entry true policyS604k16h16 16 16 43015 33007 4 676385278706 58819 78426 = true := by
  decide +kernel

private theorem partS604k16h16_58 : entry true policyS604k16h16 16 16 33007 11193 4 388354 58819 78426 = true := by
  decide +kernel

private theorem chainS604k16h16_59 : ChainAt true policyS604k16h16 16 16 11193 58819 78426 :=
  ChainAt.close (by decide +kernel : min 78426 (Maple.exteriorCost 11193) < 58819)

private theorem chainS604k16h16_45 : ChainAt true policyS604k16h16 16 16 57702 39213 78426 :=
  ChainAt.split (mid:=58819) (ChainAt.cons partS604k16h16_46 (ChainAt.cons partS604k16h16_47 (ChainAt.cons partS604k16h16_48 (ChainAt.cons partS604k16h16_49 (ChainAt.cons partS604k16h16_50 (ChainAt.cons partS604k16h16_51 (chainS604k16h16_52))))))) (ChainAt.cons partS604k16h16_53 (ChainAt.cons partS604k16h16_54 (ChainAt.cons partS604k16h16_55 (ChainAt.cons partS604k16h16_56 (ChainAt.cons partS604k16h16_57 (ChainAt.cons partS604k16h16_58 (chainS604k16h16_59)))))))

private theorem chainS604k16h16_44 : ChainAt true policyS604k16h16 16 16 57966 39213 78426 :=
  ChainAt.cons partS604k16h16_44 (chainS604k16h16_45)

private theorem chainS604k16h16_20 : ChainAt true policyS604k16h16 16 16 63025 0 78426 :=
  ChainAt.split (mid:=39213) (ChainAt.cons partS604k16h16_21 (ChainAt.cons partS604k16h16_22 (ChainAt.cons partS604k16h16_23 (ChainAt.cons partS604k16h16_24 (ChainAt.cons partS604k16h16_25 (chainS604k16h16_26)))))) (ChainAt.cons partS604k16h16_38 (ChainAt.cons partS604k16h16_39 (ChainAt.cons partS604k16h16_40 (ChainAt.cons partS604k16h16_41 (ChainAt.cons partS604k16h16_42 (ChainAt.cons partS604k16h16_43 (chainS604k16h16_44)))))))

private theorem partS604k16h16_60 : entry true policyS604k16h16 16 16 72275 68064 4 904403 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_61 : entry true policyS604k16h16 16 16 68064 64957 4 857657 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_62 : entry true policyS604k16h16 16 16 64957 62616 4 821051 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_63 : entry true policyS604k16h16 16 16 62616 60363 5 792069 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_64 : entry true policyS604k16h16 16 16 60363 57989 5 762861 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_65 : entry true policyS604k16h16 16 16 57989 55341 5 730467 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_66 : entry true policyS604k16h16 16 16 55341 52352 5 692013 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_67 : entry true policyS604k16h16 16 16 52352 48694 5 644953 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_68 : entry true policyS604k16h16 16 16 48694 42623 4 580242 78426 1000000 = true := by
  decide +kernel

private theorem partS604k16h16_69 : entry true policyS604k16h16 16 16 42623 28686 4 603791045512 78426 1000000 = true := by
  decide +kernel

private theorem chainS604k16h16_70 : ChainAt true policyS604k16h16 16 16 28686 78426 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 28686) < 78426)

private theorem chainS604k16h16_14 : ChainAt true policyS604k16h16 16 16 72275 0 1000000 :=
  ChainAt.split (mid:=78426) (ChainAt.cons partS604k16h16_15 (ChainAt.cons partS604k16h16_16 (ChainAt.cons partS604k16h16_17 (ChainAt.cons partS604k16h16_18 (ChainAt.cons partS604k16h16_19 (chainS604k16h16_20)))))) (ChainAt.cons partS604k16h16_60 (ChainAt.cons partS604k16h16_61 (ChainAt.cons partS604k16h16_62 (ChainAt.cons partS604k16h16_63 (ChainAt.cons partS604k16h16_64 (ChainAt.cons partS604k16h16_65 (ChainAt.cons partS604k16h16_66 (ChainAt.cons partS604k16h16_67 (ChainAt.cons partS604k16h16_68 (ChainAt.cons partS604k16h16_69 (chainS604k16h16_70)))))))))))

private theorem chainS604k16h16_13 : ChainAt true policyS604k16h16 16 16 72510 0 1000000 :=
  ChainAt.cons partS604k16h16_13 (chainS604k16h16_14)

private theorem coverS604k16h16 : Covers true policyS604k16h16 16 16 :=
  ChainAt.cons partS604k16h16_0 (ChainAt.cons partS604k16h16_1 (ChainAt.cons partS604k16h16_2 (ChainAt.cons partS604k16h16_3 (ChainAt.cons partS604k16h16_4 (ChainAt.cons partS604k16h16_5 (ChainAt.cons partS604k16h16_6 (ChainAt.cons partS604k16h16_7 (ChainAt.cons partS604k16h16_8 (ChainAt.cons partS604k16h16_9 (ChainAt.cons partS604k16h16_10 (ChainAt.cons partS604k16h16_11 (ChainAt.cons partS604k16h16_12 (chainS604k16h16_13)))))))))))))

theorem rangeS604k16h16 : Section true 604 631 16 16 :=
  section_of (p:=10027) (u:=99671) (P:=39707) coverS604k16h16 tollS604k16h16 gainS604k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
