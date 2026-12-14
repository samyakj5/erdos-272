module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 590 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS590k16h16 : Mid.Policy := ⟨590, 603, 8, 5, 10044, 100208, false⟩

private theorem gainS590k16h16 : WorstPoint.Gram.checkGain true 16 39472 590 14 = true := by
  decide +kernel

private theorem tollS590k16h16 : WorstPoint.crestToll policyS590k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS590k16h16_0 : entry true policyS590k16h16 16 16 254000 153739 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_1 : entry true policyS590k16h16 16 16 153739 131110 4 1571895 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_2 : entry true policyS590k16h16 16 16 131110 118691 4 1451877 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_3 : entry true policyS590k16h16 16 16 118691 105138 4 1381575 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_4 : entry true policyS590k16h16 16 16 105138 95394 4 1300511 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_5 : entry true policyS590k16h16 16 16 95394 89026 4 1238949 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_6 : entry true policyS590k16h16 16 16 89026 84727 4 1197001 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_7 : entry true policyS590k16h16 16 16 84727 82015 4 1167829 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_8 : entry true policyS590k16h16 16 16 82015 79975 4 1149043 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_9 : entry true policyS590k16h16 16 16 79975 78704 4 1134707 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_10 : entry true policyS590k16h16 16 16 78704 77878 4 1125681 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_11 : entry true policyS590k16h16 16 16 77878 77366 4 1119777 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_12 : entry true policyS590k16h16 16 16 77366 76976 4 1116101 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_13 : entry true policyS590k16h16 16 16 76976 76745 4 1113293 0 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_15 : entry true policyS590k16h16 16 16 76745 72035 4 1111627 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_16 : entry true policyS590k16h16 16 16 72035 69586 4 1077085 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_17 : entry true policyS590k16h16 16 16 69586 68341 4 1058679 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_18 : entry true policyS590k16h16 16 16 68341 67662 4 1049197 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_19 : entry true policyS590k16h16 16 16 67662 67317 4 1043989 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_20 : entry true policyS590k16h16 16 16 67317 67065 4 1041333 0 83761 = true := by
  decide +kernel

private theorem partS590k16h16_22 : entry true policyS590k16h16 16 16 67065 64604 4 1039389 0 41880 = true := by
  decide +kernel

private theorem partS590k16h16_23 : entry true policyS590k16h16 16 16 64604 63288 4 1020205 0 41880 = true := by
  decide +kernel

private theorem partS590k16h16_24 : entry true policyS590k16h16 16 16 63288 62638 4 1009797 0 41880 = true := by
  decide +kernel

private theorem partS590k16h16_25 : entry true policyS590k16h16 16 16 62638 62309 4 1004615 0 41880 = true := by
  decide +kernel

private theorem partS590k16h16_27 : entry true policyS590k16h16 16 16 62309 57593 4 818011819992 0 20940 = true := by
  decide +kernel

private theorem partS590k16h16_28 : entry true policyS590k16h16 16 16 57593 50281 4 838533801984 0 20940 = true := by
  decide +kernel

private theorem partS590k16h16_29 : entry true policyS590k16h16 16 16 50281 38988 4 870815771262 0 20940 = true := by
  decide +kernel

private theorem partS590k16h16_30 : entry true policyS590k16h16 16 16 38988 21052 4 921847715172 0 20940 = true := by
  decide +kernel

private theorem partS590k16h16_31 : entry true policyS590k16h16 16 16 21052 0 3 583884 0 20940 = true := by
  decide +kernel

private theorem chainS590k16h16_27 : ChainAt true policyS590k16h16 16 16 62309 0 20940 :=
  ChainAt.cons partS590k16h16_27 (ChainAt.cons partS590k16h16_28 (ChainAt.cons partS590k16h16_29 (ChainAt.cons partS590k16h16_30 (ChainAt.endAt partS590k16h16_31))))

private theorem partS590k16h16_32 : entry true policyS590k16h16 16 16 62309 58805 4 737429694508 20940 41880 = true := by
  decide +kernel

private theorem partS590k16h16_33 : entry true policyS590k16h16 16 16 58805 53442 4 752453678248 20940 41880 = true := by
  decide +kernel

private theorem partS590k16h16_34 : entry true policyS590k16h16 16 16 53442 45188 4 775685651320 20940 41880 = true := by
  decide +kernel

private theorem partS590k16h16_35 : entry true policyS590k16h16 16 16 45188 32341 4 812027603904 20940 41880 = true := by
  decide +kernel

private theorem partS590k16h16_36 : entry true policyS590k16h16 16 16 32341 11393 4 638426 20940 41880 = true := by
  decide +kernel

private theorem partS590k16h16_37 : entry true policyS590k16h16 16 16 11393 0 2 173928 20940 41880 = true := by
  decide +kernel

private theorem chainS590k16h16_32 : ChainAt true policyS590k16h16 16 16 62309 20940 41880 :=
  ChainAt.cons partS590k16h16_32 (ChainAt.cons partS590k16h16_33 (ChainAt.cons partS590k16h16_34 (ChainAt.cons partS590k16h16_35 (ChainAt.cons partS590k16h16_36 (ChainAt.endAt partS590k16h16_37)))))

private theorem chainS590k16h16_26 : ChainAt true policyS590k16h16 16 16 62309 0 41880 :=
  ChainAt.split (mid:=20940) (chainS590k16h16_27) (chainS590k16h16_32)

private theorem partS590k16h16_38 : entry true policyS590k16h16 16 16 67065 65075 4 950415 41880 83761 = true := by
  decide +kernel

private theorem partS590k16h16_39 : entry true policyS590k16h16 16 16 65075 63985 4 931769 41880 83761 = true := by
  decide +kernel

private theorem partS590k16h16_40 : entry true policyS590k16h16 16 16 63985 63399 4 921379 41880 83761 = true := by
  decide +kernel

private theorem partS590k16h16_41 : entry true policyS590k16h16 16 16 63399 63101 4 915741 41880 83761 = true := by
  decide +kernel

private theorem partS590k16h16_43 : entry true policyS590k16h16 16 16 63101 61229 4 654345567200 41880 62820 = true := by
  decide +kernel

private theorem partS590k16h16_44 : entry true policyS590k16h16 16 16 61229 58341 4 662241556754 41880 62820 = true := by
  decide +kernel

private theorem partS590k16h16_45 : entry true policyS590k16h16 16 16 58341 53895 4 674487539852 41880 62820 = true := by
  decide +kernel

private theorem partS590k16h16_46 : entry true policyS590k16h16 16 16 53895 47040 4 693497511722 41880 62820 = true := by
  decide +kernel

private theorem partS590k16h16_47 : entry true policyS590k16h16 16 16 47040 36336 4 723195462090 41880 62820 = true := by
  decide +kernel

private theorem partS590k16h16_48 : entry true policyS590k16h16 16 16 36336 18086 4 590612 41880 62820 = true := by
  decide +kernel

private theorem chainS590k16h16_49 : ChainAt true policyS590k16h16 16 16 18086 41880 62820 :=
  ChainAt.close (by decide +kernel : min 62820 (Maple.exteriorCost 18086) < 41880)

private theorem chainS590k16h16_43 : ChainAt true policyS590k16h16 16 16 63101 41880 62820 :=
  ChainAt.cons partS590k16h16_43 (ChainAt.cons partS590k16h16_44 (ChainAt.cons partS590k16h16_45 (ChainAt.cons partS590k16h16_46 (ChainAt.cons partS590k16h16_47 (ChainAt.cons partS590k16h16_48 (chainS590k16h16_49))))))

private theorem partS590k16h16_50 : entry true policyS590k16h16 16 16 63101 60771 5 852229 62820 83761 = true := by
  decide +kernel

private theorem partS590k16h16_51 : entry true policyS590k16h16 16 16 60771 58557 4 585159411132 62820 83761 = true := by
  decide +kernel

private theorem partS590k16h16_52 : entry true policyS590k16h16 16 16 58557 55196 4 594437394510 62820 83761 = true := by
  decide +kernel

private theorem partS590k16h16_53 : entry true policyS590k16h16 16 16 55196 49910 4 608605367328 62820 83761 = true := by
  decide +kernel

private theorem partS590k16h16_54 : entry true policyS590k16h16 16 16 49910 41488 4 631107318634 62820 83761 = true := by
  decide +kernel

private theorem partS590k16h16_55 : entry true policyS590k16h16 16 16 41488 26497 4 549904 62820 83761 = true := by
  decide +kernel

private theorem chainS590k16h16_56 : ChainAt true policyS590k16h16 16 16 26497 62820 83761 :=
  ChainAt.close (by decide +kernel : min 83761 (Maple.exteriorCost 26497) < 62820)

private theorem chainS590k16h16_50 : ChainAt true policyS590k16h16 16 16 63101 62820 83761 :=
  ChainAt.cons partS590k16h16_50 (ChainAt.cons partS590k16h16_51 (ChainAt.cons partS590k16h16_52 (ChainAt.cons partS590k16h16_53 (ChainAt.cons partS590k16h16_54 (ChainAt.cons partS590k16h16_55 (chainS590k16h16_56))))))

private theorem chainS590k16h16_42 : ChainAt true policyS590k16h16 16 16 63101 41880 83761 :=
  ChainAt.split (mid:=62820) (chainS590k16h16_43) (chainS590k16h16_50)

private theorem chainS590k16h16_21 : ChainAt true policyS590k16h16 16 16 67065 0 83761 :=
  ChainAt.split (mid:=41880) (ChainAt.cons partS590k16h16_22 (ChainAt.cons partS590k16h16_23 (ChainAt.cons partS590k16h16_24 (ChainAt.cons partS590k16h16_25 (chainS590k16h16_26))))) (ChainAt.cons partS590k16h16_38 (ChainAt.cons partS590k16h16_39 (ChainAt.cons partS590k16h16_40 (ChainAt.cons partS590k16h16_41 (chainS590k16h16_42)))))

private theorem partS590k16h16_57 : entry true policyS590k16h16 16 16 76745 72603 4 936473 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_58 : entry true policyS590k16h16 16 16 72603 69532 4 891883 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_59 : entry true policyS590k16h16 16 16 69532 67321 4 856955 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_60 : entry true policyS590k16h16 16 16 67321 65580 5 830663 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_61 : entry true policyS590k16h16 16 16 65580 63863 5 809199 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_62 : entry true policyS590k16h16 16 16 63863 62014 5 787299 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_63 : entry true policyS590k16h16 16 16 62014 60017 5 762811 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_64 : entry true policyS590k16h16 16 16 60017 57686 5 735169 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_65 : entry true policyS590k16h16 16 16 57686 55139 5 701083 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_66 : entry true policyS590k16h16 16 16 55139 51810 4 661134 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_67 : entry true policyS590k16h16 16 16 51810 44918 4 603394 83761 1000000 = true := by
  decide +kernel

private theorem partS590k16h16_68 : entry true policyS590k16h16 16 16 44918 29297 4 573557021470 83761 1000000 = true := by
  decide +kernel

private theorem chainS590k16h16_69 : ChainAt true policyS590k16h16 16 16 29297 83761 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 29297) < 83761)

private theorem chainS590k16h16_14 : ChainAt true policyS590k16h16 16 16 76745 0 1000000 :=
  ChainAt.split (mid:=83761) (ChainAt.cons partS590k16h16_15 (ChainAt.cons partS590k16h16_16 (ChainAt.cons partS590k16h16_17 (ChainAt.cons partS590k16h16_18 (ChainAt.cons partS590k16h16_19 (ChainAt.cons partS590k16h16_20 (chainS590k16h16_21))))))) (ChainAt.cons partS590k16h16_57 (ChainAt.cons partS590k16h16_58 (ChainAt.cons partS590k16h16_59 (ChainAt.cons partS590k16h16_60 (ChainAt.cons partS590k16h16_61 (ChainAt.cons partS590k16h16_62 (ChainAt.cons partS590k16h16_63 (ChainAt.cons partS590k16h16_64 (ChainAt.cons partS590k16h16_65 (ChainAt.cons partS590k16h16_66 (ChainAt.cons partS590k16h16_67 (ChainAt.cons partS590k16h16_68 (chainS590k16h16_69)))))))))))))

private theorem chainS590k16h16_13 : ChainAt true policyS590k16h16 16 16 76976 0 1000000 :=
  ChainAt.cons partS590k16h16_13 (chainS590k16h16_14)

private theorem coverS590k16h16 : Covers true policyS590k16h16 16 16 :=
  ChainAt.cons partS590k16h16_0 (ChainAt.cons partS590k16h16_1 (ChainAt.cons partS590k16h16_2 (ChainAt.cons partS590k16h16_3 (ChainAt.cons partS590k16h16_4 (ChainAt.cons partS590k16h16_5 (ChainAt.cons partS590k16h16_6 (ChainAt.cons partS590k16h16_7 (ChainAt.cons partS590k16h16_8 (ChainAt.cons partS590k16h16_9 (ChainAt.cons partS590k16h16_10 (ChainAt.cons partS590k16h16_11 (ChainAt.cons partS590k16h16_12 (chainS590k16h16_13)))))))))))))

theorem rangeS590k16h16 : Section true 590 603 16 16 :=
  section_of (p:=10044) (u:=100208) (P:=39472) coverS590k16h16 tollS590k16h16 gainS590k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
