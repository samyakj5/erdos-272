module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 463 to 474, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS463k15h15 : Mid.Policy := ⟨463, 474, 36, 15, 12128, 102281, false⟩

private theorem gainS463k15h15 : WorstPoint.Gram.checkGain true 15 36069 463 12 = true := by
  decide +kernel

private theorem tollS463k15h15 : WorstPoint.crestToll policyS463k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS463k15h15_1 : entry true policyS463k15h15 15 15 254000 237931 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_2 : entry true policyS463k15h15 15 15 237931 233663 3 1956129 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_3 : entry true policyS463k15h15 15 15 233663 230417 3 1938551 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_4 : entry true policyS463k15h15 15 15 230417 227163 4 1925073 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_5 : entry true policyS463k15h15 15 15 227163 223083 4 5651917117 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_6 : entry true policyS463k15h15 15 15 223083 219783 4 5653899921 0 500000 = true := by
  decide +kernel

private theorem partS463k15h15_8 : entry true policyS463k15h15 15 15 219783 202459 4 5451885693 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_9 : entry true policyS463k15h15 15 15 202459 193353 4 5251810069 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_10 : entry true policyS463k15h15 15 15 193353 187382 4 5251769129 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_11 : entry true policyS463k15h15 15 15 187382 183569 4 5051741557 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_12 : entry true policyS463k15h15 15 15 183569 176936 4 5051723851 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_13 : entry true policyS463k15h15 15 15 176936 171923 4 5051692603 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_14 : entry true policyS463k15h15 15 15 171923 169288 4 4851668395 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_15 : entry true policyS463k15h15 15 15 169288 166439 4 4851655637 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_16 : entry true policyS463k15h15 15 15 166439 164284 4 4851641729 0 250000 = true := by
  decide +kernel

private theorem partS463k15h15_18 : entry true policyS463k15h15 15 15 164284 151830 4 4651630931 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_19 : entry true policyS463k15h15 15 15 151830 142044 4 4651568267 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_20 : entry true policyS463k15h15 15 15 142044 133914 4 4651517201 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_21 : entry true policyS463k15h15 15 15 133914 128197 4 4651473423 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_22 : entry true policyS463k15h15 15 15 128197 123933 4 4451441637 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_23 : entry true policyS463k15h15 15 15 123933 116457 4 4651417817 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_24 : entry true policyS463k15h15 15 15 116457 108021 4 4653374685 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_25 : entry true policyS463k15h15 15 15 108021 101801 4 4673324335 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_26 : entry true policyS463k15h15 15 15 101801 97405 4 4673285925 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_27 : entry true policyS463k15h15 15 15 97405 94625 4 4673258065 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_28 : entry true policyS463k15h15 15 15 94625 92677 4 4673240121 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_29 : entry true policyS463k15h15 15 15 92677 91257 5 4673227389 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_30 : entry true policyS463k15h15 15 15 91257 89633 5 4673218025 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_31 : entry true policyS463k15h15 15 15 89633 87858 5 4673207225 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_32 : entry true policyS463k15h15 15 15 87858 86647 5 4673195309 0 125000 = true := by
  decide +kernel

private theorem partS463k15h15_34 : entry true policyS463k15h15 15 15 86647 78964 5 4673187109 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_35 : entry true policyS463k15h15 15 15 78964 72829 5 4693133715 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_36 : entry true policyS463k15h15 15 15 72829 68287 5 4493088967 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_37 : entry true policyS463k15h15 15 15 68287 65054 5 4493054765 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_38 : entry true policyS463k15h15 15 15 65054 62774 5 4493029721 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_39 : entry true policyS463k15h15 15 15 62774 61170 4 780309787498 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_40 : entry true policyS463k15h15 15 15 61170 58938 4 787123781426 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_41 : entry true policyS463k15h15 15 15 58938 56072 4 796647772732 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_42 : entry true policyS463k15h15 15 15 56072 51549 4 952182 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_43 : entry true policyS463k15h15 15 15 51549 43936 4 913178 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_44 : entry true policyS463k15h15 15 15 43936 30915 4 843438 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_45 : entry true policyS463k15h15 15 15 30915 8627 4 708308 0 62500 = true := by
  decide +kernel

private theorem partS463k15h15_46 : entry true policyS463k15h15 15 15 8627 0 2 376528 0 62500 = true := by
  decide +kernel

private theorem chainS463k15h15_41 : ChainAt true policyS463k15h15 15 15 58938 0 62500 :=
  ChainAt.cons partS463k15h15_41 (ChainAt.cons partS463k15h15_42 (ChainAt.cons partS463k15h15_43 (ChainAt.cons partS463k15h15_44 (ChainAt.cons partS463k15h15_45 (ChainAt.endAt partS463k15h15_46)))))

private theorem partS463k15h15_47 : entry true policyS463k15h15 15 15 86647 76739 5 4875084601 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_48 : entry true policyS463k15h15 15 15 76739 69044 5 4894997131 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_49 : entry true policyS463k15h15 15 15 69044 63658 5 4894922505 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_50 : entry true policyS463k15h15 15 15 63658 60037 5 4894865753 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_51 : entry true policyS463k15h15 15 15 60037 57362 4 820086 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_52 : entry true policyS463k15h15 15 15 57362 52830 4 788346 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_53 : entry true policyS463k15h15 15 15 52830 44381 4 730754 62500 125000 = true := by
  decide +kernel

private theorem partS463k15h15_54 : entry true policyS463k15h15 15 15 44381 28050 4 605102 62500 125000 = true := by
  decide +kernel

private theorem chainS463k15h15_55 : ChainAt true policyS463k15h15 15 15 28050 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28050) < 62500)

private theorem chainS463k15h15_54 : ChainAt true policyS463k15h15 15 15 44381 62500 125000 :=
  ChainAt.cons partS463k15h15_54 (chainS463k15h15_55)

private theorem chainS463k15h15_33 : ChainAt true policyS463k15h15 15 15 86647 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS463k15h15_34 (ChainAt.cons partS463k15h15_35 (ChainAt.cons partS463k15h15_36 (ChainAt.cons partS463k15h15_37 (ChainAt.cons partS463k15h15_38 (ChainAt.cons partS463k15h15_39 (ChainAt.cons partS463k15h15_40 (chainS463k15h15_41)))))))) (ChainAt.cons partS463k15h15_47 (ChainAt.cons partS463k15h15_48 (ChainAt.cons partS463k15h15_49 (ChainAt.cons partS463k15h15_50 (ChainAt.cons partS463k15h15_51 (ChainAt.cons partS463k15h15_52 (ChainAt.cons partS463k15h15_53 (chainS463k15h15_54))))))))

private theorem chainS463k15h15_27 : ChainAt true policyS463k15h15 15 15 97405 0 125000 :=
  ChainAt.cons partS463k15h15_27 (ChainAt.cons partS463k15h15_28 (ChainAt.cons partS463k15h15_29 (ChainAt.cons partS463k15h15_30 (ChainAt.cons partS463k15h15_31 (ChainAt.cons partS463k15h15_32 (chainS463k15h15_33))))))

private theorem partS463k15h15_56 : entry true policyS463k15h15 15 15 164284 146408 4 4851560253 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_57 : entry true policyS463k15h15 15 15 146408 126500 4 4851445191 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_58 : entry true policyS463k15h15 15 15 126500 110899 4 5053302407 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_59 : entry true policyS463k15h15 15 15 110899 99932 4 5075174889 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_60 : entry true policyS463k15h15 15 15 99932 89851 5 5075073349 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_61 : entry true policyS463k15h15 15 15 89851 78333 5 5074967265 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_62 : entry true policyS463k15h15 15 15 78333 65864 5 5094822081 125000 250000 = true := by
  decide +kernel

private theorem partS463k15h15_63 : entry true policyS463k15h15 15 15 65864 51340 5 4896600961 125000 250000 = true := by
  decide +kernel

private theorem chainS463k15h15_64 : ChainAt true policyS463k15h15 15 15 51340 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51340) < 125000)

private theorem chainS463k15h15_17 : ChainAt true policyS463k15h15 15 15 164284 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS463k15h15_18 (ChainAt.cons partS463k15h15_19 (ChainAt.cons partS463k15h15_20 (ChainAt.cons partS463k15h15_21 (ChainAt.cons partS463k15h15_22 (ChainAt.cons partS463k15h15_23 (ChainAt.cons partS463k15h15_24 (ChainAt.cons partS463k15h15_25 (ChainAt.cons partS463k15h15_26 (chainS463k15h15_27)))))))))) (ChainAt.cons partS463k15h15_56 (ChainAt.cons partS463k15h15_57 (ChainAt.cons partS463k15h15_58 (ChainAt.cons partS463k15h15_59 (ChainAt.cons partS463k15h15_60 (ChainAt.cons partS463k15h15_61 (ChainAt.cons partS463k15h15_62 (ChainAt.cons partS463k15h15_63 (chainS463k15h15_64)))))))))

private theorem chainS463k15h15_13 : ChainAt true policyS463k15h15 15 15 176936 0 250000 :=
  ChainAt.cons partS463k15h15_13 (ChainAt.cons partS463k15h15_14 (ChainAt.cons partS463k15h15_15 (ChainAt.cons partS463k15h15_16 (chainS463k15h15_17))))

private theorem partS463k15h15_65 : entry true policyS463k15h15 15 15 219783 197450 4 1834109 250000 500000 = true := by
  decide +kernel

private theorem partS463k15h15_66 : entry true policyS463k15h15 15 15 197450 178499 4 5451697549 250000 500000 = true := by
  decide +kernel

private theorem partS463k15h15_67 : entry true policyS463k15h15 15 15 178499 163266 4 1556659 250000 500000 = true := by
  decide +kernel

private theorem partS463k15h15_68 : entry true policyS463k15h15 15 15 163266 142700 4 1433579 250000 500000 = true := by
  decide +kernel

private theorem partS463k15h15_69 : entry true policyS463k15h15 15 15 142700 121565 4 1235207 250000 500000 = true := by
  decide +kernel

private theorem partS463k15h15_70 : entry true policyS463k15h15 15 15 121565 97699 5 946635 250000 500000 = true := by
  decide +kernel

private theorem chainS463k15h15_71 : ChainAt true policyS463k15h15 15 15 97699 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 97699) < 250000)

private theorem chainS463k15h15_70 : ChainAt true policyS463k15h15 15 15 121565 250000 500000 :=
  ChainAt.cons partS463k15h15_70 (chainS463k15h15_71)

private theorem chainS463k15h15_7 : ChainAt true policyS463k15h15 15 15 219783 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS463k15h15_8 (ChainAt.cons partS463k15h15_9 (ChainAt.cons partS463k15h15_10 (ChainAt.cons partS463k15h15_11 (ChainAt.cons partS463k15h15_12 (chainS463k15h15_13)))))) (ChainAt.cons partS463k15h15_65 (ChainAt.cons partS463k15h15_66 (ChainAt.cons partS463k15h15_67 (ChainAt.cons partS463k15h15_68 (ChainAt.cons partS463k15h15_69 (chainS463k15h15_70))))))

private theorem partS463k15h15_72 : entry true policyS463k15h15 15 15 254000 214791 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS463k15h15_73 : entry true policyS463k15h15 15 15 214791 168660 4 1665801 500000 1000000 = true := by
  decide +kernel

private theorem chainS463k15h15_74 : ChainAt true policyS463k15h15 15 15 168660 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 168660) < 500000)

private theorem chainS463k15h15_0 : ChainAt true policyS463k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS463k15h15_1 (ChainAt.cons partS463k15h15_2 (ChainAt.cons partS463k15h15_3 (ChainAt.cons partS463k15h15_4 (ChainAt.cons partS463k15h15_5 (ChainAt.cons partS463k15h15_6 (chainS463k15h15_7))))))) (ChainAt.cons partS463k15h15_72 (ChainAt.cons partS463k15h15_73 (chainS463k15h15_74)))

private theorem coverS463k15h15 : Covers true policyS463k15h15 15 15 :=
  chainS463k15h15_0

theorem rangeS463k15h15 : Section true 463 474 15 15 :=
  section_of (N:=463) (M:=474) (k:=15) (H:=15) (p:=12128) (u:=102281) (P:=36069) coverS463k15h15 tollS463k15h15 gainS463k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
