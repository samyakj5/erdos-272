module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 755 to 762, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW755k20h20 : Mid.Policy := ⟨755, 762, 8, 5, 8979, 98465, false⟩

private theorem gainW755k20h20 : WorstPoint.Gram.checkGain false 20 43194 755 8 = true := by
  decide +kernel

private theorem tollW755k20h20 : WorstPoint.hitToll policyW755k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW755k20h20_0 : entry false policyW755k20h20 20 20 254000 139994 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_1 : entry false policyW755k20h20 20 20 139994 121560 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_2 : entry false policyW755k20h20 20 20 121560 108147 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_3 : entry false policyW755k20h20 20 20 108147 99363 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_4 : entry false policyW755k20h20 20 20 99363 94304 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_5 : entry false policyW755k20h20 20 20 94304 91614 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_6 : entry false policyW755k20h20 20 20 91614 90052 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_7 : entry false policyW755k20h20 20 20 90052 89236 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_8 : entry false policyW755k20h20 20 20 89236 88842 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_10 : entry false policyW755k20h20 20 20 88842 83866 5 1999 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_11 : entry false policyW755k20h20 20 20 83866 81492 5 1999 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_12 : entry false policyW755k20h20 20 20 81492 78628 5 1252465 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_13 : entry false policyW755k20h20 20 20 78628 76938 5 1184351 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_14 : entry false policyW755k20h20 20 20 76938 76084 5 1156229 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_15 : entry false policyW755k20h20 20 20 76084 75713 5 1143619 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_16 : entry false policyW755k20h20 20 20 75713 75465 5 1138399 0 98555 = true := by
  decide +kernel

private theorem partW755k20h20_18 : entry false policyW755k20h20 20 20 75465 72829 5 1134987 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_19 : entry false policyW755k20h20 20 20 72829 70698 5 1101848 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_20 : entry false policyW755k20h20 20 20 70698 67393 5 1078220 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_21 : entry false policyW755k20h20 20 20 67393 62614 5 1045420 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_22 : entry false policyW755k20h20 20 20 62614 55475 5 1003766 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_23 : entry false policyW755k20h20 20 20 55475 44723 5 944926 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_24 : entry false policyW755k20h20 20 20 44723 27503 5 848714 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_25 : entry false policyW755k20h20 20 20 27503 0 4 666162 0 49277 = true := by
  decide +kernel

private theorem partW755k20h20_26 : entry false policyW755k20h20 20 20 75465 74865 5 1134987 49277 98555 = true := by
  decide +kernel

private theorem partW755k20h20_27 : entry false policyW755k20h20 20 20 74865 74561 5 1126969 49277 98555 = true := by
  decide +kernel

private theorem partW755k20h20_29 : entry false policyW755k20h20 20 20 74561 72803 5 1123025 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_30 : entry false policyW755k20h20 20 20 72803 71134 5 1101544 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_31 : entry false policyW755k20h20 20 20 71134 68557 5 1082870 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_32 : entry false policyW755k20h20 20 20 68557 64734 5 1056524 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_33 : entry false policyW755k20h20 20 20 64734 59005 5 1021550 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_34 : entry false policyW755k20h20 20 20 59005 50328 5 974438 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_35 : entry false policyW755k20h20 20 20 50328 36738 5 900158 49277 73916 = true := by
  decide +kernel

private theorem partW755k20h20_36 : entry false policyW755k20h20 20 20 36738 13417 5 769488 49277 73916 = true := by
  decide +kernel

private theorem chainW755k20h20_37 : ChainAt false policyW755k20h20 20 20 13417 49277 73916 :=
  ChainAt.close (by decide +kernel : min 73916 (Maple.exteriorCost 13417) < 49277)

private theorem chainW755k20h20_35 : ChainAt false policyW755k20h20 20 20 50328 49277 73916 :=
  ChainAt.cons partW755k20h20_35 (ChainAt.cons partW755k20h20_36 (chainW755k20h20_37))

private theorem partW755k20h20_38 : entry false policyW755k20h20 20 20 74561 73594 5 1123025 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_39 : entry false policyW755k20h20 20 20 73594 73058 5 1110950 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_40 : entry false policyW755k20h20 20 20 73058 72231 5 1104534 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_41 : entry false policyW755k20h20 20 20 72231 70821 5 1094978 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_42 : entry false policyW755k20h20 20 20 70821 68690 5 1079522 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_43 : entry false policyW755k20h20 20 20 68690 65520 5 1057822 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_44 : entry false policyW755k20h20 20 20 65520 60740 5 1028410 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_45 : entry false policyW755k20h20 20 20 60740 53285 5 988620 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_46 : entry false policyW755k20h20 20 20 53285 41465 5 926142 73916 98555 = true := by
  decide +kernel

private theorem partW755k20h20_47 : entry false policyW755k20h20 20 20 41465 20044 5 817320 73916 98555 = true := by
  decide +kernel

private theorem chainW755k20h20_48 : ChainAt false policyW755k20h20 20 20 20044 73916 98555 :=
  ChainAt.close (by decide +kernel : min 98555 (Maple.exteriorCost 20044) < 73916)

private theorem chainW755k20h20_44 : ChainAt false policyW755k20h20 20 20 65520 73916 98555 :=
  ChainAt.cons partW755k20h20_44 (ChainAt.cons partW755k20h20_45 (ChainAt.cons partW755k20h20_46 (ChainAt.cons partW755k20h20_47 (chainW755k20h20_48))))

private theorem chainW755k20h20_28 : ChainAt false policyW755k20h20 20 20 74561 49277 98555 :=
  ChainAt.split (mid:=73916) (ChainAt.cons partW755k20h20_29 (ChainAt.cons partW755k20h20_30 (ChainAt.cons partW755k20h20_31 (ChainAt.cons partW755k20h20_32 (ChainAt.cons partW755k20h20_33 (ChainAt.cons partW755k20h20_34 (chainW755k20h20_35))))))) (ChainAt.cons partW755k20h20_38 (ChainAt.cons partW755k20h20_39 (ChainAt.cons partW755k20h20_40 (ChainAt.cons partW755k20h20_41 (ChainAt.cons partW755k20h20_42 (ChainAt.cons partW755k20h20_43 (chainW755k20h20_44)))))))

private theorem chainW755k20h20_17 : ChainAt false policyW755k20h20 20 20 75465 0 98555 :=
  ChainAt.split (mid:=49277) (ChainAt.cons partW755k20h20_18 (ChainAt.cons partW755k20h20_19 (ChainAt.cons partW755k20h20_20 (ChainAt.cons partW755k20h20_21 (ChainAt.cons partW755k20h20_22 (ChainAt.cons partW755k20h20_23 (ChainAt.cons partW755k20h20_24 (ChainAt.endAt partW755k20h20_25)))))))) (ChainAt.cons partW755k20h20_26 (ChainAt.cons partW755k20h20_27 (chainW755k20h20_28)))

private theorem chainW755k20h20_13 : ChainAt false policyW755k20h20 20 20 78628 0 98555 :=
  ChainAt.cons partW755k20h20_13 (ChainAt.cons partW755k20h20_14 (ChainAt.cons partW755k20h20_15 (ChainAt.cons partW755k20h20_16 (chainW755k20h20_17))))

private theorem partW755k20h20_49 : entry false policyW755k20h20 20 20 88842 87593 5 1999 98555 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_50 : entry false policyW755k20h20 20 20 87593 86485 5 1999 98555 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_51 : entry false policyW755k20h20 20 20 86485 85903 5 1999 98555 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_52 : entry false policyW755k20h20 20 20 85903 85595 5 1999 98555 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_54 : entry false policyW755k20h20 20 20 85595 83241 5 1999 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_55 : entry false policyW755k20h20 20 20 83241 81992 5 1999 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_56 : entry false policyW755k20h20 20 20 81992 79849 5 1271983 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_57 : entry false policyW755k20h20 20 20 79849 78369 5 1208643 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_58 : entry false policyW755k20h20 20 20 78369 77517 5 1179701 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_59 : entry false policyW755k20h20 20 20 77517 77029 5 1165323 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_60 : entry false policyW755k20h20 20 20 77029 76757 5 1157627 98555 143809 = true := by
  decide +kernel

private theorem partW755k20h20_62 : entry false policyW755k20h20 20 20 76757 75354 5 1153481 98555 121182 = true := by
  decide +kernel

private theorem partW755k20h20_63 : entry false policyW755k20h20 20 20 75354 74568 5 1133479 98555 121182 = true := by
  decide +kernel

private theorem partW755k20h20_64 : entry false policyW755k20h20 20 20 74568 74010 5 1123115 98555 121182 = true := by
  decide +kernel

private theorem partW755k20h20_65 : entry false policyW755k20h20 20 20 74010 73717 5 1116061 98555 121182 = true := by
  decide +kernel

private theorem partW755k20h20_67 : entry false policyW755k20h20 20 20 73717 72496 5 1112449 98555 109868 = true := by
  decide +kernel

private theorem partW755k20h20_68 : entry false policyW755k20h20 20 20 72496 70717 5 1097996 98555 109868 = true := by
  decide +kernel

private theorem partW755k20h20_69 : entry false policyW755k20h20 20 20 70717 68008 5 1078420 98555 109868 = true := by
  decide +kernel

private theorem partW755k20h20_70 : entry false policyW755k20h20 20 20 68008 63835 5 1051232 98555 109868 = true := by
  decide +kernel

private theorem partW755k20h20_71 : entry false policyW755k20h20 20 20 63835 57187 5 1013886 98555 109868 = true := by
  decide +kernel

private theorem partW755k20h20_72 : entry false policyW755k20h20 20 20 57187 46556 5 959354 98555 109868 = true := by
  decide +kernel

private theorem chainW755k20h20_73 : ChainAt false policyW755k20h20 20 20 46556 98555 109868 :=
  ChainAt.close (by decide +kernel : min 109868 (Maple.exteriorCost 46556) < 98555)

private theorem partW755k20h20_74 : entry false policyW755k20h20 20 20 73717 72601 5 1112449 109868 121182 = true := by
  decide +kernel

private theorem partW755k20h20_75 : entry false policyW755k20h20 20 20 72601 71034 5 1099204 109868 121182 = true := by
  decide +kernel

private theorem partW755k20h20_76 : entry false policyW755k20h20 20 20 71034 68503 5 1081796 109868 121182 = true := by
  decide +kernel

private theorem partW755k20h20_77 : entry false policyW755k20h20 20 20 68503 64561 5 1056000 109868 121182 = true := by
  decide +kernel

private theorem partW755k20h20_78 : entry false policyW755k20h20 20 20 64561 58213 5 1020062 109868 121182 = true := by
  decide +kernel

private theorem partW755k20h20_79 : entry false policyW755k20h20 20 20 58213 47569 5 967896 109868 121182 = true := by
  decide +kernel

private theorem chainW755k20h20_80 : ChainAt false policyW755k20h20 20 20 47569 109868 121182 :=
  ChainAt.close (by decide +kernel : min 121182 (Maple.exteriorCost 47569) < 109868)

private theorem chainW755k20h20_66 : ChainAt false policyW755k20h20 20 20 73717 98555 121182 :=
  ChainAt.split (mid:=109868) (ChainAt.cons partW755k20h20_67 (ChainAt.cons partW755k20h20_68 (ChainAt.cons partW755k20h20_69 (ChainAt.cons partW755k20h20_70 (ChainAt.cons partW755k20h20_71 (ChainAt.cons partW755k20h20_72 (chainW755k20h20_73))))))) (ChainAt.cons partW755k20h20_74 (ChainAt.cons partW755k20h20_75 (ChainAt.cons partW755k20h20_76 (ChainAt.cons partW755k20h20_77 (ChainAt.cons partW755k20h20_78 (ChainAt.cons partW755k20h20_79 (chainW755k20h20_80)))))))

private theorem partW755k20h20_81 : entry false policyW755k20h20 20 20 76757 75499 5 1153481 121182 143809 = true := by
  decide +kernel

private theorem partW755k20h20_82 : entry false policyW755k20h20 20 20 75499 74777 5 1135451 121182 143809 = true := by
  decide +kernel

private theorem partW755k20h20_83 : entry false policyW755k20h20 20 20 74777 74236 5 1125821 121182 143809 = true := by
  decide +kernel

private theorem partW755k20h20_84 : entry false policyW755k20h20 20 20 74236 73910 5 1118891 121182 143809 = true := by
  decide +kernel

private theorem partW755k20h20_86 : entry false policyW755k20h20 20 20 73910 72724 5 1114821 121182 132495 = true := by
  decide +kernel

private theorem partW755k20h20_87 : entry false policyW755k20h20 20 20 72724 71193 5 1100626 121182 132495 = true := by
  decide +kernel

private theorem partW755k20h20_88 : entry false policyW755k20h20 20 20 71193 68601 5 1083506 121182 132495 = true := by
  decide +kernel

private theorem partW755k20h20_89 : entry false policyW755k20h20 20 20 68601 64431 5 1056952 121182 132495 = true := by
  decide +kernel

private theorem partW755k20h20_90 : entry false policyW755k20h20 20 20 64431 57502 5 1018946 121182 132495 = true := by
  decide +kernel

private theorem partW755k20h20_91 : entry false policyW755k20h20 20 20 57502 43869 5 961984 121182 132495 = true := by
  decide +kernel

private theorem chainW755k20h20_92 : ChainAt false policyW755k20h20 20 20 43869 121182 132495 :=
  ChainAt.close (by decide +kernel : min 132495 (Maple.exteriorCost 43869) < 121182)

private theorem partW755k20h20_93 : entry false policyW755k20h20 20 20 73910 72642 5 1114821 132495 143809 = true := by
  decide +kernel

private theorem partW755k20h20_94 : entry false policyW755k20h20 20 20 72642 70934 5 1099678 132495 143809 = true := by
  decide +kernel

private theorem partW755k20h20_95 : entry false policyW755k20h20 20 20 70934 67796 5 1080726 132495 143809 = true := by
  decide +kernel

private theorem partW755k20h20_96 : entry false policyW755k20h20 20 20 67796 62504 5 1049216 132495 143809 = true := by
  decide +kernel

private theorem partW755k20h20_97 : entry false policyW755k20h20 20 20 62504 51963 5 1002870 132495 143809 = true := by
  decide +kernel

private theorem chainW755k20h20_98 : ChainAt false policyW755k20h20 20 20 51963 132495 143809 :=
  ChainAt.close (by decide +kernel : min 143809 (Maple.exteriorCost 51963) < 132495)

private theorem chainW755k20h20_85 : ChainAt false policyW755k20h20 20 20 73910 121182 143809 :=
  ChainAt.split (mid:=132495) (ChainAt.cons partW755k20h20_86 (ChainAt.cons partW755k20h20_87 (ChainAt.cons partW755k20h20_88 (ChainAt.cons partW755k20h20_89 (ChainAt.cons partW755k20h20_90 (ChainAt.cons partW755k20h20_91 (chainW755k20h20_92))))))) (ChainAt.cons partW755k20h20_93 (ChainAt.cons partW755k20h20_94 (ChainAt.cons partW755k20h20_95 (ChainAt.cons partW755k20h20_96 (ChainAt.cons partW755k20h20_97 (chainW755k20h20_98))))))

private theorem chainW755k20h20_61 : ChainAt false policyW755k20h20 20 20 76757 98555 143809 :=
  ChainAt.split (mid:=121182) (ChainAt.cons partW755k20h20_62 (ChainAt.cons partW755k20h20_63 (ChainAt.cons partW755k20h20_64 (ChainAt.cons partW755k20h20_65 (chainW755k20h20_66))))) (ChainAt.cons partW755k20h20_81 (ChainAt.cons partW755k20h20_82 (ChainAt.cons partW755k20h20_83 (ChainAt.cons partW755k20h20_84 (chainW755k20h20_85)))))

private theorem partW755k20h20_99 : entry false policyW755k20h20 20 20 85595 83712 5 1999 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_100 : entry false policyW755k20h20 20 20 83712 82399 5 1999 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_101 : entry false policyW755k20h20 20 20 82399 79957 5 1295073 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_102 : entry false policyW755k20h20 20 20 79957 77688 5 1211029 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_103 : entry false policyW755k20h20 20 20 77688 75771 5 1168107 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_104 : entry false policyW755k20h20 20 20 75771 74167 5 1139205 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_105 : entry false policyW755k20h20 20 20 74167 72652 5 1118023 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_106 : entry false policyW755k20h20 20 20 72652 70509 5 1099792 143809 1000000 = true := by
  decide +kernel

private theorem partW755k20h20_107 : entry false policyW755k20h20 20 20 70509 65985 5 1076230 143809 1000000 = true := by
  decide +kernel

private theorem chainW755k20h20_108 : ChainAt false policyW755k20h20 20 20 65985 143809 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 65985) < 143809)

private theorem chainW755k20h20_53 : ChainAt false policyW755k20h20 20 20 85595 98555 1000000 :=
  ChainAt.split (mid:=143809) (ChainAt.cons partW755k20h20_54 (ChainAt.cons partW755k20h20_55 (ChainAt.cons partW755k20h20_56 (ChainAt.cons partW755k20h20_57 (ChainAt.cons partW755k20h20_58 (ChainAt.cons partW755k20h20_59 (ChainAt.cons partW755k20h20_60 (chainW755k20h20_61)))))))) (ChainAt.cons partW755k20h20_99 (ChainAt.cons partW755k20h20_100 (ChainAt.cons partW755k20h20_101 (ChainAt.cons partW755k20h20_102 (ChainAt.cons partW755k20h20_103 (ChainAt.cons partW755k20h20_104 (ChainAt.cons partW755k20h20_105 (ChainAt.cons partW755k20h20_106 (ChainAt.cons partW755k20h20_107 (chainW755k20h20_108))))))))))

private theorem chainW755k20h20_52 : ChainAt false policyW755k20h20 20 20 85903 98555 1000000 :=
  ChainAt.cons partW755k20h20_52 (chainW755k20h20_53)

private theorem chainW755k20h20_9 : ChainAt false policyW755k20h20 20 20 88842 0 1000000 :=
  ChainAt.split (mid:=98555) (ChainAt.cons partW755k20h20_10 (ChainAt.cons partW755k20h20_11 (ChainAt.cons partW755k20h20_12 (chainW755k20h20_13)))) (ChainAt.cons partW755k20h20_49 (ChainAt.cons partW755k20h20_50 (ChainAt.cons partW755k20h20_51 (chainW755k20h20_52))))

private theorem coverW755k20h20 : Covers false policyW755k20h20 20 20 :=
  ChainAt.cons partW755k20h20_0 (ChainAt.cons partW755k20h20_1 (ChainAt.cons partW755k20h20_2 (ChainAt.cons partW755k20h20_3 (ChainAt.cons partW755k20h20_4 (ChainAt.cons partW755k20h20_5 (ChainAt.cons partW755k20h20_6 (ChainAt.cons partW755k20h20_7 (ChainAt.cons partW755k20h20_8 (chainW755k20h20_9)))))))))

theorem rangeW755k20h20 : Section false 755 762 20 20 :=
  section_of (p:=8979) (u:=98465) (P:=43194) coverW755k20h20 tollW755k20h20 gainW755k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
