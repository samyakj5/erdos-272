module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k16h16 : Mid.Policy := ⟨690, 739, 8, 5, 9148, 97908, false⟩

private theorem gainS690k16h16 : WorstPoint.Gram.checkGain true 16 40403 690 50 = true := by
  decide +kernel

private theorem tollS690k16h16 : WorstPoint.hitToll policyS690k16h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k16h16_0 : entry true policyS690k16h16 16 16 254000 139242 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_1 : entry true policyS690k16h16 16 16 139242 115496 4 1495807 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_2 : entry true policyS690k16h16 16 16 115496 95626 4 1362591 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_3 : entry true policyS690k16h16 16 16 95626 82084 4 1240141 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_4 : entry true policyS690k16h16 16 16 82084 73069 4 1149215 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_5 : entry true policyS690k16h16 16 16 73069 66675 4 1084453 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_6 : entry true policyS690k16h16 16 16 66675 61909 4 1036063 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_7 : entry true policyS690k16h16 16 16 61909 58424 4 998463 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_8 : entry true policyS690k16h16 16 16 58424 55853 4 970045 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_9 : entry true policyS690k16h16 16 16 55853 53893 4 948531 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_10 : entry true policyS690k16h16 16 16 53893 52522 4 931797 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_11 : entry true policyS690k16h16 16 16 52522 51540 4 919909 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_12 : entry true policyS690k16h16 16 16 51540 50791 4 911299 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_13 : entry true policyS690k16h16 16 16 50791 50128 4 904677 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_14 : entry true policyS690k16h16 16 16 50128 49665 4 898773 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_15 : entry true policyS690k16h16 16 16 49665 49339 4 894627 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_16 : entry true policyS690k16h16 16 16 49339 49104 4 891697 0 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_18 : entry true policyS690k16h16 16 16 49104 45952 4 889579 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_19 : entry true policyS690k16h16 16 16 45952 43988 4 860659 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_20 : entry true policyS690k16h16 16 16 43988 42731 4 842135 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_21 : entry true policyS690k16h16 16 16 42731 41966 4 830061 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_22 : entry true policyS690k16h16 16 16 41966 41481 4 822627 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_23 : entry true policyS690k16h16 16 16 41481 41165 4 817877 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_24 : entry true policyS690k16h16 16 16 41165 40882 4 814769 0 51786 = true := by
  decide +kernel

private theorem partS690k16h16_26 : entry true policyS690k16h16 16 16 40882 39163 4 811973 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_27 : entry true policyS690k16h16 16 16 39163 38097 4 794787 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_28 : entry true policyS690k16h16 16 16 38097 37324 4 783941 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_29 : entry true policyS690k16h16 16 16 37324 36028 4 775978 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_30 : entry true policyS690k16h16 16 16 36028 33150 4 762442 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_31 : entry true policyS690k16h16 16 16 33150 26900 4 731486 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_32 : entry true policyS690k16h16 16 16 26900 12899 4 659250 0 25893 = true := by
  decide +kernel

private theorem partS690k16h16_33 : entry true policyS690k16h16 16 16 12899 0 2 457496 0 25893 = true := by
  decide +kernel

private theorem chainS690k16h16_27 : ChainAt true policyS690k16h16 16 16 39163 0 25893 :=
  ChainAt.cons partS690k16h16_27 (ChainAt.cons partS690k16h16_28 (ChainAt.cons partS690k16h16_29 (ChainAt.cons partS690k16h16_30 (ChainAt.cons partS690k16h16_31 (ChainAt.cons partS690k16h16_32 (ChainAt.endAt partS690k16h16_33))))))

private theorem partS690k16h16_34 : entry true policyS690k16h16 16 16 40882 40154 4 811973 25893 51786 = true := by
  decide +kernel

private theorem partS690k16h16_35 : entry true policyS690k16h16 16 16 40154 39725 4 804741 25893 51786 = true := by
  decide +kernel

private theorem partS690k16h16_36 : entry true policyS690k16h16 16 16 39725 39448 4 800447 25893 51786 = true := by
  decide +kernel

private theorem partS690k16h16_38 : entry true policyS690k16h16 16 16 39448 38292 4 797663 25893 38839 = true := by
  decide +kernel

private theorem partS690k16h16_39 : entry true policyS690k16h16 16 16 38292 35889 4 785934 25893 38839 = true := by
  decide +kernel

private theorem partS690k16h16_40 : entry true policyS690k16h16 16 16 35889 30595 4 760976 25893 38839 = true := by
  decide +kernel

private theorem partS690k16h16_41 : entry true policyS690k16h16 16 16 30595 18797 4 702858 25893 38839 = true := by
  decide +kernel

private theorem partS690k16h16_42 : entry true policyS690k16h16 16 16 18797 0 3 551610 25893 38839 = true := by
  decide +kernel

private theorem partS690k16h16_43 : entry true policyS690k16h16 16 16 39448 37481 4 797662 38839 51786 = true := by
  decide +kernel

private theorem partS690k16h16_44 : entry true policyS690k16h16 16 16 37481 33154 4 777602 38839 51786 = true := by
  decide +kernel

private theorem partS690k16h16_45 : entry true policyS690k16h16 16 16 33154 23558 4 731530 38839 51786 = true := by
  decide +kernel

private theorem partS690k16h16_46 : entry true policyS690k16h16 16 16 23558 728 4 617146 38839 51786 = true := by
  decide +kernel

private theorem chainS690k16h16_47 : ChainAt true policyS690k16h16 16 16 728 38839 51786 :=
  ChainAt.close (by decide +kernel : min 51786 (Maple.exteriorCost 728) < 38839)

private theorem chainS690k16h16_37 : ChainAt true policyS690k16h16 16 16 39448 25893 51786 :=
  ChainAt.split (mid:=38839) (ChainAt.cons partS690k16h16_38 (ChainAt.cons partS690k16h16_39 (ChainAt.cons partS690k16h16_40 (ChainAt.cons partS690k16h16_41 (ChainAt.endAt partS690k16h16_42))))) (ChainAt.cons partS690k16h16_43 (ChainAt.cons partS690k16h16_44 (ChainAt.cons partS690k16h16_45 (ChainAt.cons partS690k16h16_46 (chainS690k16h16_47)))))

private theorem chainS690k16h16_35 : ChainAt true policyS690k16h16 16 16 40154 25893 51786 :=
  ChainAt.cons partS690k16h16_35 (ChainAt.cons partS690k16h16_36 (chainS690k16h16_37))

private theorem chainS690k16h16_25 : ChainAt true policyS690k16h16 16 16 40882 0 51786 :=
  ChainAt.split (mid:=25893) (ChainAt.cons partS690k16h16_26 (chainS690k16h16_27)) (ChainAt.cons partS690k16h16_34 (chainS690k16h16_35))

private theorem partS690k16h16_48 : entry true policyS690k16h16 16 16 49104 47643 4 889579 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_49 : entry true policyS690k16h16 16 16 47643 46558 4 876293 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_50 : entry true policyS690k16h16 16 16 46558 45737 4 866295 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_51 : entry true policyS690k16h16 16 16 45737 44961 4 858651 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_52 : entry true policyS690k16h16 16 16 44961 44258 4 851363 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_53 : entry true policyS690k16h16 16 16 44258 43723 4 844705 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_54 : entry true policyS690k16h16 16 16 43723 43323 4 839603 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_55 : entry true policyS690k16h16 16 16 43323 43008 4 835769 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_56 : entry true policyS690k16h16 16 16 43008 42740 4 832737 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_57 : entry true policyS690k16h16 16 16 42740 42495 4 830149 51786 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_59 : entry true policyS690k16h16 16 16 42495 41097 4 827775 51786 70366 = true := by
  decide +kernel

private theorem partS690k16h16_60 : entry true policyS690k16h16 16 16 41097 40039 4 814097 51786 70366 = true := by
  decide +kernel

private theorem partS690k16h16_61 : entry true policyS690k16h16 16 16 40039 38048 4 803590 51786 70366 = true := by
  decide +kernel

private theorem partS690k16h16_62 : entry true policyS690k16h16 16 16 38048 33526 4 783436 51786 70366 = true := by
  decide +kernel

private theorem partS690k16h16_63 : entry true policyS690k16h16 16 16 33526 23198 4 735606 51786 70366 = true := by
  decide +kernel

private theorem chainS690k16h16_64 : ChainAt true policyS690k16h16 16 16 23198 51786 70366 :=
  ChainAt.close (by decide +kernel : min 70366 (Maple.exteriorCost 23198) < 51786)

private theorem partS690k16h16_65 : entry true policyS690k16h16 16 16 42495 40322 5 827775 70366 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_66 : entry true policyS690k16h16 16 16 40322 35942 4 806414 70366 1000000 = true := by
  decide +kernel

private theorem partS690k16h16_67 : entry true policyS690k16h16 16 16 35942 24762 4 761536 70366 1000000 = true := by
  decide +kernel

private theorem chainS690k16h16_68 : ChainAt true policyS690k16h16 16 16 24762 70366 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24762) < 70366)

private theorem chainS690k16h16_58 : ChainAt true policyS690k16h16 16 16 42495 51786 1000000 :=
  ChainAt.split (mid:=70366) (ChainAt.cons partS690k16h16_59 (ChainAt.cons partS690k16h16_60 (ChainAt.cons partS690k16h16_61 (ChainAt.cons partS690k16h16_62 (ChainAt.cons partS690k16h16_63 (chainS690k16h16_64)))))) (ChainAt.cons partS690k16h16_65 (ChainAt.cons partS690k16h16_66 (ChainAt.cons partS690k16h16_67 (chainS690k16h16_68))))

private theorem chainS690k16h16_57 : ChainAt true policyS690k16h16 16 16 42740 51786 1000000 :=
  ChainAt.cons partS690k16h16_57 (chainS690k16h16_58)

private theorem chainS690k16h16_17 : ChainAt true policyS690k16h16 16 16 49104 0 1000000 :=
  ChainAt.split (mid:=51786) (ChainAt.cons partS690k16h16_18 (ChainAt.cons partS690k16h16_19 (ChainAt.cons partS690k16h16_20 (ChainAt.cons partS690k16h16_21 (ChainAt.cons partS690k16h16_22 (ChainAt.cons partS690k16h16_23 (ChainAt.cons partS690k16h16_24 (chainS690k16h16_25)))))))) (ChainAt.cons partS690k16h16_48 (ChainAt.cons partS690k16h16_49 (ChainAt.cons partS690k16h16_50 (ChainAt.cons partS690k16h16_51 (ChainAt.cons partS690k16h16_52 (ChainAt.cons partS690k16h16_53 (ChainAt.cons partS690k16h16_54 (ChainAt.cons partS690k16h16_55 (ChainAt.cons partS690k16h16_56 (chainS690k16h16_57))))))))))

private theorem chainS690k16h16_13 : ChainAt true policyS690k16h16 16 16 50791 0 1000000 :=
  ChainAt.cons partS690k16h16_13 (ChainAt.cons partS690k16h16_14 (ChainAt.cons partS690k16h16_15 (ChainAt.cons partS690k16h16_16 (chainS690k16h16_17))))

private theorem coverS690k16h16 : Covers true policyS690k16h16 16 16 :=
  ChainAt.cons partS690k16h16_0 (ChainAt.cons partS690k16h16_1 (ChainAt.cons partS690k16h16_2 (ChainAt.cons partS690k16h16_3 (ChainAt.cons partS690k16h16_4 (ChainAt.cons partS690k16h16_5 (ChainAt.cons partS690k16h16_6 (ChainAt.cons partS690k16h16_7 (ChainAt.cons partS690k16h16_8 (ChainAt.cons partS690k16h16_9 (ChainAt.cons partS690k16h16_10 (ChainAt.cons partS690k16h16_11 (ChainAt.cons partS690k16h16_12 (chainS690k16h16_13)))))))))))))

theorem rangeS690k16h16 : Section true 690 739 16 16 :=
  section_of (p:=9148) (u:=97908) (P:=40403) coverS690k16h16 tollS690k16h16 gainS690k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
