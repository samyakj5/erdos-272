module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 453, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k17h17 : Mid.Policy := ⟨450, 453, 36, 17, 12898, 101059, false⟩

private theorem gainP450k17h17 : WorstPoint.Gram.checkGain false 17 32487 450 4 = true := by
  decide +kernel

private theorem tollP450k17h17 : WorstPoint.crestToll policyP450k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k17h17_1 : entry false policyP450k17h17 17 17 254000 242529 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP450k17h17_2 : entry false policyP450k17h17 17 17 242529 240619 4 6255981145 0 500000 = true := by
  decide +kernel

private theorem partP450k17h17_4 : entry false policyP450k17h17 17 17 240619 225108 4 5855972973 0 250000 = true := by
  decide +kernel

private theorem partP450k17h17_5 : entry false policyP450k17h17 17 17 225108 214898 4 5851908673 0 250000 = true := by
  decide +kernel

private theorem partP450k17h17_6 : entry false policyP450k17h17 17 17 214898 209666 4 5655864939 0 250000 = true := by
  decide +kernel

private theorem partP450k17h17_7 : entry false policyP450k17h17 17 17 209666 205956 4 5453842027 0 250000 = true := by
  decide +kernel

private theorem partP450k17h17_8 : entry false policyP450k17h17 17 17 205956 204206 4 5453825749 0 250000 = true := by
  decide +kernel

private theorem partP450k17h17_10 : entry false policyP450k17h17 17 17 204206 192825 4 5253817821 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_11 : entry false policyP450k17h17 17 17 192825 185480 4 5051766525 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_12 : entry false policyP450k17h17 17 17 185480 179951 4 5051732747 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_13 : entry false policyP450k17h17 17 17 179951 174471 4 5051706877 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_14 : entry false policyP450k17h17 17 17 174471 170039 4 5051680841 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_15 : entry false policyP450k17h17 17 17 170039 167806 4 5051659483 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_16 : entry false policyP450k17h17 17 17 167806 164656 4 4851648417 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_17 : entry false policyP450k17h17 17 17 164656 163128 4 4851632965 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_18 : entry false policyP450k17h17 17 17 163128 161505 4 4853625419 0 125000 = true := by
  decide +kernel

private theorem partP450k17h17_20 : entry false policyP450k17h17 17 17 161505 152509 4 4853617361 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_21 : entry false policyP450k17h17 17 17 152509 145238 4 4853571951 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_22 : entry false policyP450k17h17 17 17 145238 140194 4 4651534057 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_23 : entry false policyP450k17h17 17 17 140194 136928 5 4653507353 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_24 : entry false policyP450k17h17 17 17 136928 134317 5 4653489805 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_25 : entry false policyP450k17h17 17 17 134317 132835 5 4653475625 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_26 : entry false policyP450k17h17 17 17 132835 130321 5 4653467515 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_27 : entry false policyP450k17h17 17 17 130321 129100 5 4673453675 0 62500 = true := by
  decide +kernel

private theorem partP450k17h17_29 : entry false policyP450k17h17 17 17 129100 122815 5 4673446893 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_30 : entry false policyP450k17h17 17 17 122815 116776 5 4673411473 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_31 : entry false policyP450k17h17 17 17 116776 111226 5 4673376575 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_32 : entry false policyP450k17h17 17 17 111226 106677 4 573139912162 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_33 : entry false policyP450k17h17 17 17 106677 100108 4 590595902052 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_34 : entry false policyP450k17h17 17 17 100108 90789 4 616065886658 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_35 : entry false policyP450k17h17 17 17 90789 77886 4 652749862998 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_36 : entry false policyP450k17h17 17 17 77886 60528 4 704673825996 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_37 : entry false policyP450k17h17 17 17 60528 37953 4 776775765872 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_38 : entry false policyP450k17h17 17 17 37953 8799 4 874883659144 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_39 : entry false policyP450k17h17 17 17 8799 0 2 380212 0 31250 = true := by
  decide +kernel

private theorem partP450k17h17_40 : entry false policyP450k17h17 17 17 129100 119396 5 4873421265 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_41 : entry false policyP450k17h17 17 17 119396 111354 5 4875362431 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_42 : entry false policyP450k17h17 17 17 111354 105099 5 4875311557 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_43 : entry false policyP450k17h17 17 17 105099 98021 5 432077697696 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_44 : entry false policyP450k17h17 17 17 98021 88235 5 458561675948 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_45 : entry false policyP450k17h17 17 17 88235 75205 5 495731642892 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_46 : entry false policyP450k17h17 17 17 75205 58488 5 546275592134 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_47 : entry false policyP450k17h17 17 17 58488 37244 5 613021511012 31250 62500 = true := by
  decide +kernel

private theorem partP450k17h17_48 : entry false policyP450k17h17 17 17 37244 9534 4 658948 31250 62500 = true := by
  decide +kernel

private theorem chainP450k17h17_49 : ChainAt false policyP450k17h17 17 17 9534 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 9534) < 31250)

private theorem chainP450k17h17_28 : ChainAt false policyP450k17h17 17 17 129100 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k17h17_29 (ChainAt.cons partP450k17h17_30 (ChainAt.cons partP450k17h17_31 (ChainAt.cons partP450k17h17_32 (ChainAt.cons partP450k17h17_33 (ChainAt.cons partP450k17h17_34 (ChainAt.cons partP450k17h17_35 (ChainAt.cons partP450k17h17_36 (ChainAt.cons partP450k17h17_37 (ChainAt.cons partP450k17h17_38 (ChainAt.endAt partP450k17h17_39))))))))))) (ChainAt.cons partP450k17h17_40 (ChainAt.cons partP450k17h17_41 (ChainAt.cons partP450k17h17_42 (ChainAt.cons partP450k17h17_43 (ChainAt.cons partP450k17h17_44 (ChainAt.cons partP450k17h17_45 (ChainAt.cons partP450k17h17_46 (ChainAt.cons partP450k17h17_47 (ChainAt.cons partP450k17h17_48 (chainP450k17h17_49))))))))))

private theorem chainP450k17h17_27 : ChainAt false policyP450k17h17 17 17 130321 0 62500 :=
  ChainAt.cons partP450k17h17_27 (chainP450k17h17_28)

private theorem partP450k17h17_50 : entry false policyP450k17h17 17 17 161505 149068 4 4853583889 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_51 : entry false policyP450k17h17 17 17 149068 139867 4 4853513517 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_52 : entry false policyP450k17h17 17 17 139867 132515 4 4853459051 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_53 : entry false policyP450k17h17 17 17 132515 124551 5 4873413883 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_54 : entry false policyP450k17h17 17 17 124551 118019 5 4873363061 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_55 : entry false policyP450k17h17 17 17 118019 113155 5 4873319749 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_56 : entry false policyP450k17h17 17 17 113155 108867 5 4873286441 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_57 : entry false policyP450k17h17 17 17 108867 105670 5 4875256257 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_58 : entry false policyP450k17h17 17 17 105670 102870 5 4875233213 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_59 : entry false policyP450k17h17 17 17 102870 100702 5 4875212625 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_60 : entry false policyP450k17h17 17 17 100702 99012 5 4875196411 62500 125000 = true := by
  decide +kernel

private theorem partP450k17h17_62 : entry false policyP450k17h17 17 17 99012 90756 5 340627519348 62500 93750 = true := by
  decide +kernel

private theorem partP450k17h17_63 : entry false policyP450k17h17 17 17 90756 80103 5 371433485162 62500 93750 = true := by
  decide +kernel

private theorem partP450k17h17_64 : entry false policyP450k17h17 17 17 80103 66406 5 411855434756 62500 93750 = true := by
  decide +kernel

private theorem partP450k17h17_65 : entry false policyP450k17h17 17 17 66406 49194 5 465007355350 62500 93750 = true := by
  decide +kernel

private theorem partP450k17h17_66 : entry false policyP450k17h17 17 17 49194 26797 5 680210 62500 93750 = true := by
  decide +kernel

private theorem chainP450k17h17_67 : ChainAt false policyP450k17h17 17 17 26797 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 26797) < 62500)

private theorem partP450k17h17_68 : entry false policyP450k17h17 17 17 99012 92247 5 227847352736 93750 125000 = true := by
  decide +kernel

private theorem partP450k17h17_69 : entry false policyP450k17h17 17 17 92247 83284 5 252713317628 93750 125000 = true := by
  decide +kernel

private theorem partP450k17h17_70 : entry false policyP450k17h17 17 17 83284 72119 5 286107264546 93750 125000 = true := by
  decide +kernel

private theorem partP450k17h17_71 : entry false policyP450k17h17 17 17 72119 58147 5 328451183568 93750 125000 = true := by
  decide +kernel

private theorem partP450k17h17_72 : entry false policyP450k17h17 17 17 58147 39303 5 656730 93750 125000 = true := by
  decide +kernel

private theorem chainP450k17h17_73 : ChainAt false policyP450k17h17 17 17 39303 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 39303) < 93750)

private theorem chainP450k17h17_61 : ChainAt false policyP450k17h17 17 17 99012 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP450k17h17_62 (ChainAt.cons partP450k17h17_63 (ChainAt.cons partP450k17h17_64 (ChainAt.cons partP450k17h17_65 (ChainAt.cons partP450k17h17_66 (chainP450k17h17_67)))))) (ChainAt.cons partP450k17h17_68 (ChainAt.cons partP450k17h17_69 (ChainAt.cons partP450k17h17_70 (ChainAt.cons partP450k17h17_71 (ChainAt.cons partP450k17h17_72 (chainP450k17h17_73))))))

private theorem chainP450k17h17_57 : ChainAt false policyP450k17h17 17 17 108867 62500 125000 :=
  ChainAt.cons partP450k17h17_57 (ChainAt.cons partP450k17h17_58 (ChainAt.cons partP450k17h17_59 (ChainAt.cons partP450k17h17_60 (chainP450k17h17_61))))

private theorem chainP450k17h17_19 : ChainAt false policyP450k17h17 17 17 161505 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k17h17_20 (ChainAt.cons partP450k17h17_21 (ChainAt.cons partP450k17h17_22 (ChainAt.cons partP450k17h17_23 (ChainAt.cons partP450k17h17_24 (ChainAt.cons partP450k17h17_25 (ChainAt.cons partP450k17h17_26 (chainP450k17h17_27)))))))) (ChainAt.cons partP450k17h17_50 (ChainAt.cons partP450k17h17_51 (ChainAt.cons partP450k17h17_52 (ChainAt.cons partP450k17h17_53 (ChainAt.cons partP450k17h17_54 (ChainAt.cons partP450k17h17_55 (ChainAt.cons partP450k17h17_56 (chainP450k17h17_57))))))))

private theorem chainP450k17h17_13 : ChainAt false policyP450k17h17 17 17 179951 0 125000 :=
  ChainAt.cons partP450k17h17_13 (ChainAt.cons partP450k17h17_14 (ChainAt.cons partP450k17h17_15 (ChainAt.cons partP450k17h17_16 (ChainAt.cons partP450k17h17_17 (ChainAt.cons partP450k17h17_18 (chainP450k17h17_19))))))

private theorem partP450k17h17_74 : entry false policyP450k17h17 17 17 204206 186896 4 5453786821 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_75 : entry false policyP450k17h17 17 17 186896 176193 4 5251693025 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_76 : entry false policyP450k17h17 17 17 176193 166958 4 5051631761 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_77 : entry false policyP450k17h17 17 17 166958 158602 4 5053576803 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_78 : entry false policyP450k17h17 17 17 158602 152585 4 5053525017 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_79 : entry false policyP450k17h17 17 17 152585 145883 4 5053486373 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_80 : entry false policyP450k17h17 17 17 145883 138812 4 5055441847 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_81 : entry false policyP450k17h17 17 17 138812 133598 4 5053392967 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_82 : entry false policyP450k17h17 17 17 133598 129243 5 5055355533 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_83 : entry false policyP450k17h17 17 17 129243 125974 5 5055323253 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_84 : entry false policyP450k17h17 17 17 125974 123844 5 5075298385 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_85 : entry false policyP450k17h17 17 17 123844 121661 5 5075281841 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_86 : entry false policyP450k17h17 17 17 121661 120427 5 5075264603 125000 250000 = true := by
  decide +kernel

private theorem partP450k17h17_88 : entry false policyP450k17h17 17 17 120427 113512 5 5075254727 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_89 : entry false policyP450k17h17 17 17 113512 107227 5 5075197461 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_90 : entry false policyP450k17h17 17 17 107227 102069 5 5075142193 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_91 : entry false policyP450k17h17 17 17 102069 98398 5 5075094105 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_92 : entry false policyP450k17h17 17 17 98398 95710 5 5075058117 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_93 : entry false policyP450k17h17 17 17 95710 93566 5 5075030699 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_94 : entry false policyP450k17h17 17 17 93566 91900 5 5095008131 125000 187500 = true := by
  decide +kernel

private theorem partP450k17h17_96 : entry false policyP450k17h17 17 17 91900 85019 5 142251127252 125000 156250 = true := by
  decide +kernel

private theorem partP450k17h17_97 : entry false policyP450k17h17 17 17 85019 76193 5 167521072754 125000 156250 = true := by
  decide +kernel

private theorem partP450k17h17_98 : entry false policyP450k17h17 17 17 76193 64858 5 200370986020 125000 156250 = true := by
  decide +kernel

private theorem partP450k17h17_99 : entry false policyP450k17h17 17 17 64858 45227 5 243316814906 125000 156250 = true := by
  decide +kernel

private theorem chainP450k17h17_100 : ChainAt false policyP450k17h17 17 17 45227 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 45227) < 125000)

private theorem partP450k17h17_101 : entry false policyP450k17h17 17 17 91900 85691 5 31848913314 156250 187500 = true := by
  decide +kernel

private theorem partP450k17h17_102 : entry false policyP450k17h17 17 17 85691 77408 5 54356839524 156250 187500 = true := by
  decide +kernel

private theorem partP450k17h17_103 : entry false policyP450k17h17 17 17 77408 60910 5 84746695818 156250 187500 = true := by
  decide +kernel

private theorem chainP450k17h17_104 : ChainAt false policyP450k17h17 17 17 60910 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 60910) < 156250)

private theorem chainP450k17h17_95 : ChainAt false policyP450k17h17 17 17 91900 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP450k17h17_96 (ChainAt.cons partP450k17h17_97 (ChainAt.cons partP450k17h17_98 (ChainAt.cons partP450k17h17_99 (chainP450k17h17_100))))) (ChainAt.cons partP450k17h17_101 (ChainAt.cons partP450k17h17_102 (ChainAt.cons partP450k17h17_103 (chainP450k17h17_104))))

private theorem chainP450k17h17_91 : ChainAt false policyP450k17h17 17 17 102069 125000 187500 :=
  ChainAt.cons partP450k17h17_91 (ChainAt.cons partP450k17h17_92 (ChainAt.cons partP450k17h17_93 (ChainAt.cons partP450k17h17_94 (chainP450k17h17_95))))

private theorem partP450k17h17_105 : entry false policyP450k17h17 17 17 120427 109717 5 5275138573 187500 250000 = true := by
  decide +kernel

private theorem partP450k17h17_106 : entry false policyP450k17h17 17 17 109717 100404 5 5275014639 187500 250000 = true := by
  decide +kernel

private theorem partP450k17h17_107 : entry false policyP450k17h17 17 17 100404 90051 5 5274882357 187500 250000 = true := by
  decide +kernel

private theorem partP450k17h17_108 : entry false policyP450k17h17 17 17 90051 76388 5 665380 187500 250000 = true := by
  decide +kernel

private theorem chainP450k17h17_109 : ChainAt false policyP450k17h17 17 17 76388 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 76388) < 187500)

private theorem chainP450k17h17_108 : ChainAt false policyP450k17h17 17 17 90051 187500 250000 :=
  ChainAt.cons partP450k17h17_108 (chainP450k17h17_109)

private theorem chainP450k17h17_87 : ChainAt false policyP450k17h17 17 17 120427 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP450k17h17_88 (ChainAt.cons partP450k17h17_89 (ChainAt.cons partP450k17h17_90 (chainP450k17h17_91)))) (ChainAt.cons partP450k17h17_105 (ChainAt.cons partP450k17h17_106 (ChainAt.cons partP450k17h17_107 (chainP450k17h17_108))))

private theorem chainP450k17h17_77 : ChainAt false policyP450k17h17 17 17 166958 125000 250000 :=
  ChainAt.cons partP450k17h17_77 (ChainAt.cons partP450k17h17_78 (ChainAt.cons partP450k17h17_79 (ChainAt.cons partP450k17h17_80 (ChainAt.cons partP450k17h17_81 (ChainAt.cons partP450k17h17_82 (ChainAt.cons partP450k17h17_83 (ChainAt.cons partP450k17h17_84 (ChainAt.cons partP450k17h17_85 (ChainAt.cons partP450k17h17_86 (chainP450k17h17_87))))))))))

private theorem chainP450k17h17_9 : ChainAt false policyP450k17h17 17 17 204206 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k17h17_10 (ChainAt.cons partP450k17h17_11 (ChainAt.cons partP450k17h17_12 (chainP450k17h17_13)))) (ChainAt.cons partP450k17h17_74 (ChainAt.cons partP450k17h17_75 (ChainAt.cons partP450k17h17_76 (chainP450k17h17_77))))

private theorem partP450k17h17_110 : entry false policyP450k17h17 17 17 240619 218091 4 1954107 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_111 : entry false policyP450k17h17 17 17 218091 202414 4 5855829741 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_112 : entry false policyP450k17h17 17 17 202414 191025 4 5855730947 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_113 : entry false policyP450k17h17 17 17 191025 184325 4 5453653433 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_114 : entry false policyP450k17h17 17 17 184325 175667 4 5453605533 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_115 : entry false policyP450k17h17 17 17 175667 163413 4 5455540345 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_116 : entry false policyP450k17h17 17 17 163413 148575 4 5253440097 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_117 : entry false policyP450k17h17 17 17 148575 134304 5 5255302215 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_118 : entry false policyP450k17h17 17 17 134304 118023 5 5275141833 250000 500000 = true := by
  decide +kernel

private theorem partP450k17h17_119 : entry false policyP450k17h17 17 17 118023 101768 5 876981 250000 500000 = true := by
  decide +kernel

private theorem chainP450k17h17_120 : ChainAt false policyP450k17h17 17 17 101768 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 101768) < 250000)

private theorem chainP450k17h17_119 : ChainAt false policyP450k17h17 17 17 118023 250000 500000 :=
  ChainAt.cons partP450k17h17_119 (chainP450k17h17_120)

private theorem chainP450k17h17_3 : ChainAt false policyP450k17h17 17 17 240619 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k17h17_4 (ChainAt.cons partP450k17h17_5 (ChainAt.cons partP450k17h17_6 (ChainAt.cons partP450k17h17_7 (ChainAt.cons partP450k17h17_8 (chainP450k17h17_9)))))) (ChainAt.cons partP450k17h17_110 (ChainAt.cons partP450k17h17_111 (ChainAt.cons partP450k17h17_112 (ChainAt.cons partP450k17h17_113 (ChainAt.cons partP450k17h17_114 (ChainAt.cons partP450k17h17_115 (ChainAt.cons partP450k17h17_116 (ChainAt.cons partP450k17h17_117 (ChainAt.cons partP450k17h17_118 (chainP450k17h17_119))))))))))

private theorem partP450k17h17_121 : entry false policyP450k17h17 17 17 254000 224110 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k17h17_122 : entry false policyP450k17h17 17 17 224110 189037 4 1770351 500000 1000000 = true := by
  decide +kernel

private theorem partP450k17h17_123 : entry false policyP450k17h17 17 17 189037 144097 5 1161821 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k17h17_124 : ChainAt false policyP450k17h17 17 17 144097 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 144097) < 500000)

private theorem chainP450k17h17_0 : ChainAt false policyP450k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k17h17_1 (ChainAt.cons partP450k17h17_2 (chainP450k17h17_3))) (ChainAt.cons partP450k17h17_121 (ChainAt.cons partP450k17h17_122 (ChainAt.cons partP450k17h17_123 (chainP450k17h17_124))))

private theorem coverP450k17h17 : Covers false policyP450k17h17 17 17 :=
  chainP450k17h17_0

theorem rangeP450k17h17 : Section false 450 453 17 17 :=
  section_of (N:=450) (M:=453) (k:=17) (H:=17) (p:=12898) (u:=101059) (P:=32487) coverP450k17h17 tollP450k17h17 gainP450k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
