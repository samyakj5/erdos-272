module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 752 to 754, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW752k19h19 : Mid.Policy := ⟨752, 754, 8, 5, 8791, 98311, false⟩

private theorem gainW752k19h19 : WorstPoint.Gram.checkGain false 19 42331 752 3 = true := by
  decide +kernel

private theorem tollW752k19h19 : WorstPoint.hitToll policyW752k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW752k19h19_0 : entry false policyW752k19h19 19 19 254000 136593 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_1 : entry false policyW752k19h19 19 19 136593 116485 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_2 : entry false policyW752k19h19 19 19 116485 100383 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_3 : entry false policyW752k19h19 19 19 100383 90626 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_4 : entry false policyW752k19h19 19 19 90626 84534 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_5 : entry false policyW752k19h19 19 19 84534 80990 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_6 : entry false policyW752k19h19 19 19 80990 76789 5 1236875 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_7 : entry false policyW752k19h19 19 19 76789 73824 5 1153963 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_8 : entry false policyW752k19h19 19 19 73824 71868 5 1113761 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_9 : entry false policyW752k19h19 19 19 71868 70495 5 1090905 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_10 : entry false policyW752k19h19 19 19 70495 69391 5 1076083 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_11 : entry false policyW752k19h19 19 19 69391 68664 5 1064765 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_12 : entry false policyW752k19h19 19 19 68664 68132 5 1057569 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_13 : entry false policyW752k19h19 19 19 68132 67798 5 1052419 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_14 : entry false policyW752k19h19 19 19 67798 67551 5 1049235 0 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_16 : entry false policyW752k19h19 19 19 67551 63604 5 1046903 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_17 : entry false policyW752k19h19 19 19 63604 61203 5 1011949 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_18 : entry false policyW752k19h19 19 19 61203 59893 5 992371 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_19 : entry false policyW752k19h19 19 19 59893 59165 5 981723 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_20 : entry false policyW752k19h19 19 19 59165 58674 5 975757 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_21 : entry false policyW752k19h19 19 19 58674 58447 5 971711 0 72860 = true := by
  decide +kernel

private theorem partW752k19h19_23 : entry false policyW752k19h19 19 19 58447 56335 5 969835 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_24 : entry false policyW752k19h19 19 19 56335 55224 5 952201 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_25 : entry false policyW752k19h19 19 19 55224 53598 5 942792 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_26 : entry false policyW752k19h19 19 19 53598 50852 5 928850 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_27 : entry false policyW752k19h19 19 19 50852 46275 5 904816 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_28 : entry false policyW752k19h19 19 19 46275 38438 5 863266 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_29 : entry false policyW752k19h19 19 19 38438 24349 4 787026 0 36430 = true := by
  decide +kernel

private theorem partW752k19h19_30 : entry false policyW752k19h19 19 19 24349 0 4 626968 0 36430 = true := by
  decide +kernel

private theorem chainW752k19h19_27 : ChainAt false policyW752k19h19 19 19 50852 0 36430 :=
  ChainAt.cons partW752k19h19_27 (ChainAt.cons partW752k19h19_28 (ChainAt.cons partW752k19h19_29 (ChainAt.endAt partW752k19h19_30)))

private theorem partW752k19h19_31 : entry false policyW752k19h19 19 19 58447 57686 5 969835 36430 72860 = true := by
  decide +kernel

private theorem partW752k19h19_32 : entry false policyW752k19h19 19 19 57686 57249 5 963519 36430 72860 = true := by
  decide +kernel

private theorem partW752k19h19_33 : entry false policyW752k19h19 19 19 57249 57025 5 959873 36430 72860 = true := by
  decide +kernel

private theorem partW752k19h19_35 : entry false policyW752k19h19 19 19 57025 55705 5 957999 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_36 : entry false policyW752k19h19 19 19 55705 54555 5 946878 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_37 : entry false policyW752k19h19 19 19 54555 52658 5 937082 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_38 : entry false policyW752k19h19 19 19 52658 49438 5 920694 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_39 : entry false policyW752k19h19 19 19 49438 43886 5 892188 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_40 : entry false policyW752k19h19 19 19 43886 34144 5 840760 36430 54645 = true := by
  decide +kernel

private theorem partW752k19h19_41 : entry false policyW752k19h19 19 19 34144 16093 4 741924 36430 54645 = true := by
  decide +kernel

private theorem chainW752k19h19_42 : ChainAt false policyW752k19h19 19 19 16093 36430 54645 :=
  ChainAt.close (by decide +kernel : min 54645 (Maple.exteriorCost 16093) < 36430)

private theorem chainW752k19h19_35 : ChainAt false policyW752k19h19 19 19 57025 36430 54645 :=
  ChainAt.cons partW752k19h19_35 (ChainAt.cons partW752k19h19_36 (ChainAt.cons partW752k19h19_37 (ChainAt.cons partW752k19h19_38 (ChainAt.cons partW752k19h19_39 (ChainAt.cons partW752k19h19_40 (ChainAt.cons partW752k19h19_41 (chainW752k19h19_42)))))))

private theorem partW752k19h19_43 : entry false policyW752k19h19 19 19 57025 56090 5 957999 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_44 : entry false policyW752k19h19 19 19 56090 55464 5 950135 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_45 : entry false policyW752k19h19 19 19 55464 54488 5 944832 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_46 : entry false policyW752k19h19 19 19 54488 52823 5 936508 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_47 : entry false policyW752k19h19 19 19 52823 49993 5 922132 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_48 : entry false policyW752k19h19 19 19 49993 45006 5 897166 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_49 : entry false policyW752k19h19 19 19 45006 36212 5 851386 54645 72860 = true := by
  decide +kernel

private theorem partW752k19h19_50 : entry false policyW752k19h19 19 19 36212 19641 5 763980 54645 72860 = true := by
  decide +kernel

private theorem chainW752k19h19_51 : ChainAt false policyW752k19h19 19 19 19641 54645 72860 :=
  ChainAt.close (by decide +kernel : min 72860 (Maple.exteriorCost 19641) < 54645)

private theorem chainW752k19h19_43 : ChainAt false policyW752k19h19 19 19 57025 54645 72860 :=
  ChainAt.cons partW752k19h19_43 (ChainAt.cons partW752k19h19_44 (ChainAt.cons partW752k19h19_45 (ChainAt.cons partW752k19h19_46 (ChainAt.cons partW752k19h19_47 (ChainAt.cons partW752k19h19_48 (ChainAt.cons partW752k19h19_49 (ChainAt.cons partW752k19h19_50 (chainW752k19h19_51))))))))

private theorem chainW752k19h19_34 : ChainAt false policyW752k19h19 19 19 57025 36430 72860 :=
  ChainAt.split (mid:=54645) (chainW752k19h19_35) (chainW752k19h19_43)

private theorem chainW752k19h19_22 : ChainAt false policyW752k19h19 19 19 58447 0 72860 :=
  ChainAt.split (mid:=36430) (ChainAt.cons partW752k19h19_23 (ChainAt.cons partW752k19h19_24 (ChainAt.cons partW752k19h19_25 (ChainAt.cons partW752k19h19_26 (chainW752k19h19_27))))) (ChainAt.cons partW752k19h19_31 (ChainAt.cons partW752k19h19_32 (ChainAt.cons partW752k19h19_33 (chainW752k19h19_34))))

private theorem partW752k19h19_52 : entry false policyW752k19h19 19 19 67551 66048 5 1046903 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_53 : entry false policyW752k19h19 19 19 66048 64889 5 1033109 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_54 : entry false policyW752k19h19 19 19 64889 64044 5 1022893 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_55 : entry false policyW752k19h19 19 19 64044 63198 5 1015653 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_56 : entry false policyW752k19h19 19 19 63198 62611 5 1008569 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_57 : entry false policyW752k19h19 19 19 62611 62182 5 1003743 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_58 : entry false policyW752k19h19 19 19 62182 61911 5 1000261 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_59 : entry false policyW752k19h19 19 19 61911 61660 5 998079 72860 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_61 : entry false policyW752k19h19 19 19 61660 59868 5 996059 72860 102449 = true := by
  decide +kernel

private theorem partW752k19h19_62 : entry false policyW752k19h19 19 19 59868 58776 5 981519 72860 102449 = true := by
  decide +kernel

private theorem partW752k19h19_63 : entry false policyW752k19h19 19 19 58776 58073 5 972553 72860 102449 = true := by
  decide +kernel

private theorem partW752k19h19_64 : entry false policyW752k19h19 19 19 58073 57636 5 966735 72860 102449 = true := by
  decide +kernel

private theorem partW752k19h19_65 : entry false policyW752k19h19 19 19 57636 57364 5 963101 72860 102449 = true := by
  decide +kernel

private theorem partW752k19h19_67 : entry false policyW752k19h19 19 19 57364 56160 5 960833 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_68 : entry false policyW752k19h19 19 19 56160 55274 5 950727 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_69 : entry false policyW752k19h19 19 19 55274 53993 5 943218 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_70 : entry false policyW752k19h19 19 19 53993 51725 5 932256 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_71 : entry false policyW752k19h19 19 19 51725 47768 5 912526 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_72 : entry false policyW752k19h19 19 19 47768 40644 5 877036 72860 87654 = true := by
  decide +kernel

private theorem partW752k19h19_73 : entry false policyW752k19h19 19 19 40644 26625 5 809216 72860 87654 = true := by
  decide +kernel

private theorem chainW752k19h19_74 : ChainAt false policyW752k19h19 19 19 26625 72860 87654 :=
  ChainAt.close (by decide +kernel : min 87654 (Maple.exteriorCost 26625) < 72860)

private theorem partW752k19h19_75 : entry false policyW752k19h19 19 19 57364 55955 5 960833 87654 102449 = true := by
  decide +kernel

private theorem partW752k19h19_76 : entry false policyW752k19h19 19 19 55955 54759 5 948995 87654 102449 = true := by
  decide +kernel

private theorem partW752k19h19_77 : entry false policyW752k19h19 19 19 54759 52774 5 938826 87654 102449 = true := by
  decide +kernel

private theorem partW752k19h19_78 : entry false policyW752k19h19 19 19 52774 49221 5 921704 87654 102449 = true := by
  decide +kernel

private theorem partW752k19h19_79 : entry false policyW752k19h19 19 19 49221 42521 5 890234 87654 102449 = true := by
  decide +kernel

private theorem partW752k19h19_80 : entry false policyW752k19h19 19 19 42521 27744 5 827626 87654 102449 = true := by
  decide +kernel

private theorem chainW752k19h19_81 : ChainAt false policyW752k19h19 19 19 27744 87654 102449 :=
  ChainAt.close (by decide +kernel : min 102449 (Maple.exteriorCost 27744) < 87654)

private theorem chainW752k19h19_66 : ChainAt false policyW752k19h19 19 19 57364 72860 102449 :=
  ChainAt.split (mid:=87654) (ChainAt.cons partW752k19h19_67 (ChainAt.cons partW752k19h19_68 (ChainAt.cons partW752k19h19_69 (ChainAt.cons partW752k19h19_70 (ChainAt.cons partW752k19h19_71 (ChainAt.cons partW752k19h19_72 (ChainAt.cons partW752k19h19_73 (chainW752k19h19_74)))))))) (ChainAt.cons partW752k19h19_75 (ChainAt.cons partW752k19h19_76 (ChainAt.cons partW752k19h19_77 (ChainAt.cons partW752k19h19_78 (ChainAt.cons partW752k19h19_79 (ChainAt.cons partW752k19h19_80 (chainW752k19h19_81)))))))

private theorem chainW752k19h19_63 : ChainAt false policyW752k19h19 19 19 58776 72860 102449 :=
  ChainAt.cons partW752k19h19_63 (ChainAt.cons partW752k19h19_64 (ChainAt.cons partW752k19h19_65 (chainW752k19h19_66)))

private theorem partW752k19h19_82 : entry false policyW752k19h19 19 19 61660 59440 5 996059 102449 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_83 : entry false policyW752k19h19 19 19 59440 57467 5 978015 102449 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_84 : entry false policyW752k19h19 19 19 57467 55700 5 961693 102449 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_85 : entry false policyW752k19h19 19 19 55700 53693 5 946835 102449 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_86 : entry false policyW752k19h19 19 19 53693 49597 5 929672 102449 1000000 = true := by
  decide +kernel

private theorem partW752k19h19_87 : entry false policyW752k19h19 19 19 49597 40355 5 893616 102449 1000000 = true := by
  decide +kernel

private theorem chainW752k19h19_88 : ChainAt false policyW752k19h19 19 19 40355 102449 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 40355) < 102449)

private theorem chainW752k19h19_84 : ChainAt false policyW752k19h19 19 19 57467 102449 1000000 :=
  ChainAt.cons partW752k19h19_84 (ChainAt.cons partW752k19h19_85 (ChainAt.cons partW752k19h19_86 (ChainAt.cons partW752k19h19_87 (chainW752k19h19_88))))

private theorem chainW752k19h19_60 : ChainAt false policyW752k19h19 19 19 61660 72860 1000000 :=
  ChainAt.split (mid:=102449) (ChainAt.cons partW752k19h19_61 (ChainAt.cons partW752k19h19_62 (chainW752k19h19_63))) (ChainAt.cons partW752k19h19_82 (ChainAt.cons partW752k19h19_83 (chainW752k19h19_84)))

private theorem chainW752k19h19_15 : ChainAt false policyW752k19h19 19 19 67551 0 1000000 :=
  ChainAt.split (mid:=72860) (ChainAt.cons partW752k19h19_16 (ChainAt.cons partW752k19h19_17 (ChainAt.cons partW752k19h19_18 (ChainAt.cons partW752k19h19_19 (ChainAt.cons partW752k19h19_20 (ChainAt.cons partW752k19h19_21 (chainW752k19h19_22))))))) (ChainAt.cons partW752k19h19_52 (ChainAt.cons partW752k19h19_53 (ChainAt.cons partW752k19h19_54 (ChainAt.cons partW752k19h19_55 (ChainAt.cons partW752k19h19_56 (ChainAt.cons partW752k19h19_57 (ChainAt.cons partW752k19h19_58 (ChainAt.cons partW752k19h19_59 (chainW752k19h19_60)))))))))

private theorem chainW752k19h19_13 : ChainAt false policyW752k19h19 19 19 68132 0 1000000 :=
  ChainAt.cons partW752k19h19_13 (ChainAt.cons partW752k19h19_14 (chainW752k19h19_15))

private theorem coverW752k19h19 : Covers false policyW752k19h19 19 19 :=
  ChainAt.cons partW752k19h19_0 (ChainAt.cons partW752k19h19_1 (ChainAt.cons partW752k19h19_2 (ChainAt.cons partW752k19h19_3 (ChainAt.cons partW752k19h19_4 (ChainAt.cons partW752k19h19_5 (ChainAt.cons partW752k19h19_6 (ChainAt.cons partW752k19h19_7 (ChainAt.cons partW752k19h19_8 (ChainAt.cons partW752k19h19_9 (ChainAt.cons partW752k19h19_10 (ChainAt.cons partW752k19h19_11 (ChainAt.cons partW752k19h19_12 (chainW752k19h19_13)))))))))))))

theorem rangeW752k19h19 : Section false 752 754 19 19 :=
  section_of (p:=8791) (u:=98311) (P:=42331) coverW752k19h19 tollW752k19h19 gainW752k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
