module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 456, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k13h13 : Mid.Policy := ⟨450, 456, 36, 13, 10902, 96698, false⟩

private theorem gainW450k13h13 : WorstPoint.Gram.checkGain false 13 24714 450 7 = true := by
  decide +kernel

private theorem tollW450k13h13 : WorstPoint.crestToll policyW450k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k13h13_1 : entry false policyW450k13h13 13 13 254000 239909 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW450k13h13_2 : entry false policyW450k13h13 13 13 239909 236133 2 1964223 0 500000 = true := by
  decide +kernel

private theorem partW450k13h13_4 : entry false policyW450k13h13 13 13 236133 224283 2 1948743 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_5 : entry false policyW450k13h13 13 13 224283 214722 2 5049904391 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_6 : entry false policyW450k13h13 13 13 214722 207303 2 5049863575 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_7 : entry false policyW450k13h13 13 13 207303 200929 2 5049831271 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_8 : entry false policyW450k13h13 13 13 200929 196575 2 5049803055 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_9 : entry false policyW450k13h13 13 13 196575 194717 2 4849783321 0 250000 = true := by
  decide +kernel

private theorem partW450k13h13_11 : entry false policyW450k13h13 13 13 194717 181700 3 4649774719 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_12 : entry false policyW450k13h13 13 13 181700 169793 3 4449714501 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_13 : entry false policyW450k13h13 13 13 169793 159460 3 4449657687 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_14 : entry false policyW450k13h13 13 13 159460 151189 3 4249606547 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_15 : entry false policyW450k13h13 13 13 151189 144516 3 4249564571 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_16 : entry false policyW450k13h13 13 13 144516 139113 3 4249529861 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_17 : entry false policyW450k13h13 13 13 139113 134542 3 4049500965 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_18 : entry false policyW450k13h13 13 13 134542 130951 3 4249476449 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_19 : entry false policyW450k13h13 13 13 130951 127653 3 4049456537 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_20 : entry false policyW450k13h13 13 13 127653 124503 3 4249438393 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_21 : entry false policyW450k13h13 13 13 124503 117933 3 4251420651 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_22 : entry false policyW450k13h13 13 13 117933 109377 3 4251382907 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_23 : entry false policyW450k13h13 13 13 109377 101556 3 4251332139 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_24 : entry false policyW450k13h13 13 13 101556 94956 3 4251283967 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_25 : entry false policyW450k13h13 13 13 94956 90372 3 4051241649 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_26 : entry false policyW450k13h13 13 13 90372 87647 3 4051211529 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_27 : entry false policyW450k13h13 13 13 87647 85518 3 4051193261 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_28 : entry false policyW450k13h13 13 13 85518 84180 4 4051178791 0 125000 = true := by
  decide +kernel

private theorem partW450k13h13_30 : entry false policyW450k13h13 13 13 84180 75354 4 4071169623 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_31 : entry false policyW450k13h13 13 13 75354 68262 4 4071107099 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_32 : entry false policyW450k13h13 13 13 68262 62838 4 4071054151 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_33 : entry false policyW450k13h13 13 13 62838 58637 4 4071011773 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_34 : entry false policyW450k13h13 13 13 58637 55518 4 4070977675 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_35 : entry false policyW450k13h13 13 13 55518 52926 4 4072951565 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_36 : entry false policyW450k13h13 13 13 52926 51117 4 4072929301 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_37 : entry false policyW450k13h13 13 13 51117 49914 4 4072913437 0 62500 = true := by
  decide +kernel

private theorem partW450k13h13_39 : entry false policyW450k13h13 13 13 49914 45388 4 3892902551 0 31250 = true := by
  decide +kernel

private theorem partW450k13h13_40 : entry false policyW450k13h13 13 13 45388 41575 4 3892861073 0 31250 = true := by
  decide +kernel

private theorem partW450k13h13_41 : entry false policyW450k13h13 13 13 41575 38712 4 3892824491 0 31250 = true := by
  decide +kernel

private theorem partW450k13h13_42 : entry false policyW450k13h13 13 13 38712 36707 4 3892795909 0 31250 = true := by
  decide +kernel

private theorem partW450k13h13_43 : entry false policyW450k13h13 13 13 36707 35313 4 3892775257 0 31250 = true := by
  decide +kernel

private theorem partW450k13h13_45 : entry false policyW450k13h13 13 13 35313 32627 4 3690760363 0 15625 = true := by
  decide +kernel

private theorem partW450k13h13_46 : entry false policyW450k13h13 13 13 32627 30852 4 3690731209 0 15625 = true := by
  decide +kernel

private theorem partW450k13h13_48 : entry false policyW450k13h13 13 13 30852 29128 4 3692711283 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_49 : entry false policyW450k13h13 13 13 29128 27977 4 3692691371 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_50 : entry false policyW450k13h13 13 13 27977 27184 4 3692677747 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_51 : entry false policyW450k13h13 13 13 27184 25643 4 960665625168 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_52 : entry false policyW450k13h13 13 13 25643 22381 4 967907613444 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_53 : entry false policyW450k13h13 13 13 22381 15278 4 983339586750 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_54 : entry false policyW450k13h13 13 13 15278 0 3 1071199570616 0 7812 = true := by
  decide +kernel

private theorem partW450k13h13_55 : entry false policyW450k13h13 13 13 30852 28918 4 3692681113 7812 15625 = true := by
  decide +kernel

private theorem partW450k13h13_56 : entry false policyW450k13h13 13 13 28918 27628 4 3692657119 7812 15625 = true := by
  decide +kernel

private theorem partW450k13h13_57 : entry false policyW450k13h13 13 13 27628 25904 4 927659564560 7812 15625 = true := by
  decide +kernel

private theorem partW450k13h13_58 : entry false policyW450k13h13 13 13 25904 22229 4 935705549804 7812 15625 = true := by
  decide +kernel

private theorem partW450k13h13_59 : entry false policyW450k13h13 13 13 22229 14142 4 952983515282 7812 15625 = true := by
  decide +kernel

private theorem partW450k13h13_60 : entry false policyW450k13h13 13 13 14142 0 3 1045235470852 7812 15625 = true := by
  decide +kernel

private theorem chainW450k13h13_47 : ChainAt false policyW450k13h13 13 13 30852 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partW450k13h13_48 (ChainAt.cons partW450k13h13_49 (ChainAt.cons partW450k13h13_50 (ChainAt.cons partW450k13h13_51 (ChainAt.cons partW450k13h13_52 (ChainAt.cons partW450k13h13_53 (ChainAt.endAt partW450k13h13_54))))))) (ChainAt.cons partW450k13h13_55 (ChainAt.cons partW450k13h13_56 (ChainAt.cons partW450k13h13_57 (ChainAt.cons partW450k13h13_58 (ChainAt.cons partW450k13h13_59 (ChainAt.endAt partW450k13h13_60))))))

private theorem partW450k13h13_61 : entry false policyW450k13h13 13 13 35313 32844 4 3892704211 15625 31250 = true := by
  decide +kernel

private theorem partW450k13h13_62 : entry false policyW450k13h13 13 13 32844 31226 4 3892673769 15625 31250 = true := by
  decide +kernel

private theorem partW450k13h13_64 : entry false policyW450k13h13 13 13 31226 29042 4 3692652801 15625 23437 = true := by
  decide +kernel

private theorem partW450k13h13_65 : entry false policyW450k13h13 13 13 29042 27402 4 3692623595 15625 23437 = true := by
  decide +kernel

private theorem partW450k13h13_66 : entry false policyW450k13h13 13 13 27402 24705 4 897915494886 15625 23437 = true := by
  decide +kernel

private theorem partW450k13h13_67 : entry false policyW450k13h13 13 13 24705 18838 4 910453467526 15625 23437 = true := by
  decide +kernel

private theorem partW450k13h13_68 : entry false policyW450k13h13 13 13 18838 5476 3 990567447988 15625 23437 = true := by
  decide +kernel

private theorem chainW450k13h13_69 : ChainAt false policyW450k13h13 13 13 5476 15625 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 5476) < 15625)

private theorem partW450k13h13_70 : entry false policyW450k13h13 13 13 31226 27466 4 3892616407 23437 31250 = true := by
  decide +kernel

private theorem partW450k13h13_71 : entry false policyW450k13h13 13 13 27466 22731 4 866959422974 23437 31250 = true := by
  decide +kernel

private theorem partW450k13h13_72 : entry false policyW450k13h13 13 13 22731 12106 4 888903363148 23437 31250 = true := by
  decide +kernel

private theorem partW450k13h13_73 : entry false policyW450k13h13 13 13 12106 0 2 1047481190992 23437 31250 = true := by
  decide +kernel

private theorem chainW450k13h13_63 : ChainAt false policyW450k13h13 13 13 31226 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partW450k13h13_64 (ChainAt.cons partW450k13h13_65 (ChainAt.cons partW450k13h13_66 (ChainAt.cons partW450k13h13_67 (ChainAt.cons partW450k13h13_68 (chainW450k13h13_69)))))) (ChainAt.cons partW450k13h13_70 (ChainAt.cons partW450k13h13_71 (ChainAt.cons partW450k13h13_72 (ChainAt.endAt partW450k13h13_73))))

private theorem chainW450k13h13_44 : ChainAt false policyW450k13h13 13 13 35313 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partW450k13h13_45 (ChainAt.cons partW450k13h13_46 (chainW450k13h13_47))) (ChainAt.cons partW450k13h13_61 (ChainAt.cons partW450k13h13_62 (chainW450k13h13_63)))

private theorem chainW450k13h13_41 : ChainAt false policyW450k13h13 13 13 41575 0 31250 :=
  ChainAt.cons partW450k13h13_41 (ChainAt.cons partW450k13h13_42 (ChainAt.cons partW450k13h13_43 (chainW450k13h13_44)))

private theorem partW450k13h13_74 : entry false policyW450k13h13 13 13 49914 44359 4 4292815117 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_75 : entry false policyW450k13h13 13 13 44359 40062 4 4092752513 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_76 : entry false policyW450k13h13 13 13 40062 36625 4 4092700003 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_77 : entry false policyW450k13h13 13 13 36625 34030 4 4092654609 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_78 : entry false policyW450k13h13 13 13 34030 32185 4 4094617843 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_79 : entry false policyW450k13h13 13 13 32185 30902 4 4094590119 31250 62500 = true := by
  decide +kernel

private theorem partW450k13h13_81 : entry false policyW450k13h13 13 13 30902 27517 4 3892569729 31250 46875 = true := by
  decide +kernel

private theorem partW450k13h13_82 : entry false policyW450k13h13 13 13 27517 24707 4 836197344354 31250 46875 = true := by
  decide +kernel

private theorem partW450k13h13_83 : entry false policyW450k13h13 13 13 24707 18312 4 453788 31250 46875 = true := by
  decide +kernel

private theorem partW450k13h13_84 : entry false policyW450k13h13 13 13 18312 0 3 284062 31250 46875 = true := by
  decide +kernel

private theorem partW450k13h13_85 : entry false policyW450k13h13 13 13 30902 25600 4 4094460925 46875 62500 = true := by
  decide +kernel

private theorem partW450k13h13_86 : entry false policyW450k13h13 13 13 25600 12887 4 784241091292 46875 62500 = true := by
  decide +kernel

private theorem chainW450k13h13_87 : ChainAt false policyW450k13h13 13 13 12887 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 12887) < 46875)

private theorem chainW450k13h13_80 : ChainAt false policyW450k13h13 13 13 30902 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partW450k13h13_81 (ChainAt.cons partW450k13h13_82 (ChainAt.cons partW450k13h13_83 (ChainAt.endAt partW450k13h13_84)))) (ChainAt.cons partW450k13h13_85 (ChainAt.cons partW450k13h13_86 (chainW450k13h13_87)))

private theorem chainW450k13h13_76 : ChainAt false policyW450k13h13 13 13 40062 31250 62500 :=
  ChainAt.cons partW450k13h13_76 (ChainAt.cons partW450k13h13_77 (ChainAt.cons partW450k13h13_78 (ChainAt.cons partW450k13h13_79 (chainW450k13h13_80))))

private theorem chainW450k13h13_38 : ChainAt false policyW450k13h13 13 13 49914 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partW450k13h13_39 (ChainAt.cons partW450k13h13_40 (chainW450k13h13_41))) (ChainAt.cons partW450k13h13_74 (ChainAt.cons partW450k13h13_75 (chainW450k13h13_76)))

private theorem partW450k13h13_88 : entry false policyW450k13h13 13 13 84180 73423 4 4473063185 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_89 : entry false policyW450k13h13 13 13 73423 64472 4 4472965373 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_90 : entry false policyW450k13h13 13 13 64472 57252 4 4472874189 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_91 : entry false policyW450k13h13 13 13 57252 51645 4 4672791681 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_92 : entry false policyW450k13h13 13 13 51645 45060 4 4472719235 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_93 : entry false policyW450k13h13 13 13 45060 38354 4 4494620897 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_94 : entry false policyW450k13h13 13 13 38354 30545 4 4294493863 62500 125000 = true := by
  decide +kernel

private theorem partW450k13h13_95 : entry false policyW450k13h13 13 13 30545 18915 4 701858897776 62500 125000 = true := by
  decide +kernel

private theorem chainW450k13h13_96 : ChainAt false policyW450k13h13 13 13 18915 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18915) < 62500)

private theorem chainW450k13h13_29 : ChainAt false policyW450k13h13 13 13 84180 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW450k13h13_30 (ChainAt.cons partW450k13h13_31 (ChainAt.cons partW450k13h13_32 (ChainAt.cons partW450k13h13_33 (ChainAt.cons partW450k13h13_34 (ChainAt.cons partW450k13h13_35 (ChainAt.cons partW450k13h13_36 (ChainAt.cons partW450k13h13_37 (chainW450k13h13_38))))))))) (ChainAt.cons partW450k13h13_88 (ChainAt.cons partW450k13h13_89 (ChainAt.cons partW450k13h13_90 (ChainAt.cons partW450k13h13_91 (ChainAt.cons partW450k13h13_92 (ChainAt.cons partW450k13h13_93 (ChainAt.cons partW450k13h13_94 (ChainAt.cons partW450k13h13_95 (chainW450k13h13_96)))))))))

private theorem chainW450k13h13_27 : ChainAt false policyW450k13h13 13 13 87647 0 125000 :=
  ChainAt.cons partW450k13h13_27 (ChainAt.cons partW450k13h13_28 (chainW450k13h13_29))

private theorem chainW450k13h13_13 : ChainAt false policyW450k13h13 13 13 169793 0 125000 :=
  ChainAt.cons partW450k13h13_13 (ChainAt.cons partW450k13h13_14 (ChainAt.cons partW450k13h13_15 (ChainAt.cons partW450k13h13_16 (ChainAt.cons partW450k13h13_17 (ChainAt.cons partW450k13h13_18 (ChainAt.cons partW450k13h13_19 (ChainAt.cons partW450k13h13_20 (ChainAt.cons partW450k13h13_21 (ChainAt.cons partW450k13h13_22 (ChainAt.cons partW450k13h13_23 (ChainAt.cons partW450k13h13_24 (ChainAt.cons partW450k13h13_25 (ChainAt.cons partW450k13h13_26 (chainW450k13h13_27))))))))))))))

private theorem partW450k13h13_97 : entry false policyW450k13h13 13 13 194717 175842 3 4849735645 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_98 : entry false policyW450k13h13 13 13 175842 158960 3 4649629311 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_99 : entry false policyW450k13h13 13 13 158960 145788 3 4449526675 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_100 : entry false policyW450k13h13 13 13 145788 127363 3 4451440599 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_101 : entry false policyW450k13h13 13 13 127363 110383 3 4451308407 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_102 : entry false policyW450k13h13 13 13 110383 98513 3 4451169743 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_103 : entry false policyW450k13h13 13 13 98513 88136 4 4451058645 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_104 : entry false policyW450k13h13 13 13 88136 75315 4 4652947169 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_105 : entry false policyW450k13h13 13 13 75315 60259 4 4672776917 125000 250000 = true := by
  decide +kernel

private theorem partW450k13h13_106 : entry false policyW450k13h13 13 13 60259 38959 4 4674422905 125000 250000 = true := by
  decide +kernel

private theorem chainW450k13h13_107 : ChainAt false policyW450k13h13 13 13 38959 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 38959) < 125000)

private theorem chainW450k13h13_99 : ChainAt false policyW450k13h13 13 13 158960 125000 250000 :=
  ChainAt.cons partW450k13h13_99 (ChainAt.cons partW450k13h13_100 (ChainAt.cons partW450k13h13_101 (ChainAt.cons partW450k13h13_102 (ChainAt.cons partW450k13h13_103 (ChainAt.cons partW450k13h13_104 (ChainAt.cons partW450k13h13_105 (ChainAt.cons partW450k13h13_106 (chainW450k13h13_107))))))))

private theorem chainW450k13h13_10 : ChainAt false policyW450k13h13 13 13 194717 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW450k13h13_11 (ChainAt.cons partW450k13h13_12 (chainW450k13h13_13))) (ChainAt.cons partW450k13h13_97 (ChainAt.cons partW450k13h13_98 (chainW450k13h13_99)))

private theorem partW450k13h13_108 : entry false policyW450k13h13 13 13 236133 209003 3 1929125 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_109 : entry false policyW450k13h13 13 13 209003 197527 3 1767559 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_110 : entry false policyW450k13h13 13 13 197527 187609 3 5049697667 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_111 : entry false policyW450k13h13 13 13 187609 178553 3 5049628863 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_112 : entry false policyW450k13h13 13 13 178553 163037 3 5051562121 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_113 : entry false policyW450k13h13 13 13 163037 139975 3 4851436455 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_114 : entry false policyW450k13h13 13 13 139975 122942 3 1204717 250000 500000 = true := by
  decide +kernel

private theorem partW450k13h13_115 : entry false policyW450k13h13 13 13 122942 105407 3 970911 250000 500000 = true := by
  decide +kernel

private theorem chainW450k13h13_116 : ChainAt false policyW450k13h13 13 13 105407 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 105407) < 250000)

private theorem chainW450k13h13_3 : ChainAt false policyW450k13h13 13 13 236133 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW450k13h13_4 (ChainAt.cons partW450k13h13_5 (ChainAt.cons partW450k13h13_6 (ChainAt.cons partW450k13h13_7 (ChainAt.cons partW450k13h13_8 (ChainAt.cons partW450k13h13_9 (chainW450k13h13_10))))))) (ChainAt.cons partW450k13h13_108 (ChainAt.cons partW450k13h13_109 (ChainAt.cons partW450k13h13_110 (ChainAt.cons partW450k13h13_111 (ChainAt.cons partW450k13h13_112 (ChainAt.cons partW450k13h13_113 (ChainAt.cons partW450k13h13_114 (ChainAt.cons partW450k13h13_115 (chainW450k13h13_116)))))))))

private theorem partW450k13h13_117 : entry false policyW450k13h13 13 13 254000 221437 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW450k13h13_118 : entry false policyW450k13h13 13 13 221437 183033 3 1741881 500000 1000000 = true := by
  decide +kernel

private theorem chainW450k13h13_119 : ChainAt false policyW450k13h13 13 13 183033 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 183033) < 500000)

private theorem chainW450k13h13_0 : ChainAt false policyW450k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW450k13h13_1 (ChainAt.cons partW450k13h13_2 (chainW450k13h13_3))) (ChainAt.cons partW450k13h13_117 (ChainAt.cons partW450k13h13_118 (chainW450k13h13_119)))

private theorem coverW450k13h13 : Covers false policyW450k13h13 13 13 :=
  chainW450k13h13_0

theorem rangeW450k13h13 : Section false 450 456 13 13 :=
  section_of (N:=450) (M:=456) (k:=13) (H:=13) (p:=10902) (u:=96698) (P:=24714) coverW450k13h13 tollW450k13h13 gainW450k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
