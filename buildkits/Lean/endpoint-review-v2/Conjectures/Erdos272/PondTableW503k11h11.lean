module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 503 to 504, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW503k11h11 : Mid.Policy := ⟨503, 504, 37, 11, 8467, 94332, false⟩

private theorem gainW503k11h11 : WorstPoint.Gram.checkGain false 11 21999 503 2 = true := by
  decide +kernel

private theorem tollW503k11h11 : WorstPoint.crestToll policyW503k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW503k11h11_0 : entry false policyW503k11h11 11 11 254000 238346 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_1 : entry false policyW503k11h11 11 11 238346 222226 2 1957829 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_2 : entry false policyW503k11h11 11 11 222226 208640 2 1890637 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_3 : entry false policyW503k11h11 11 11 208640 198314 2 1832087 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_4 : entry false policyW503k11h11 11 11 198314 190968 2 1786301 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_5 : entry false policyW503k11h11 11 11 190968 186040 2 1752997 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_6 : entry false policyW503k11h11 11 11 186040 183116 2 1730297 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_7 : entry false policyW503k11h11 11 11 183116 176706 2 1716685 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_8 : entry false policyW503k11h11 11 11 176706 171455 2 1686459 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_9 : entry false policyW503k11h11 11 11 171455 166689 2 1661287 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_10 : entry false policyW503k11h11 11 11 166689 163398 2 1638105 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_11 : entry false policyW503k11h11 11 11 163398 160533 2 1621903 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_12 : entry false policyW503k11h11 11 11 160533 158110 2 1607665 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_13 : entry false policyW503k11h11 11 11 158110 156086 2 1595523 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_14 : entry false policyW503k11h11 11 11 156086 153819 2 1585311 0 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_16 : entry false policyW503k11h11 11 11 153819 140091 2 1573793 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_17 : entry false policyW503k11h11 11 11 140091 130408 2 1502151 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_18 : entry false policyW503k11h11 11 11 130408 124889 2 1449483 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_19 : entry false policyW503k11h11 11 11 124889 114390 2 1418587 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_20 : entry false policyW503k11h11 11 11 114390 103516 2 1357865 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_21 : entry false policyW503k11h11 11 11 103516 96548 2 1291959 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_22 : entry false policyW503k11h11 11 11 96548 92383 3 1247889 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_23 : entry false policyW503k11h11 11 11 92383 89043 3 1220785 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_24 : entry false policyW503k11h11 11 11 89043 85832 3 1198605 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_25 : entry false policyW503k11h11 11 11 85832 82939 3 1176885 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_26 : entry false policyW503k11h11 11 11 82939 79529 3 1156967 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_27 : entry false policyW503k11h11 11 11 79529 75456 3 1133037 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_28 : entry false policyW503k11h11 11 11 75456 71040 3 1103773 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_29 : entry false policyW503k11h11 11 11 71040 66441 3 1071135 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_30 : entry false policyW503k11h11 11 11 66441 61853 3 1036049 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_31 : entry false policyW503k11h11 11 11 61853 57171 3 999813 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_32 : entry false policyW503k11h11 11 11 57171 52606 3 961421 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_33 : entry false policyW503k11h11 11 11 52606 48348 3 922441 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_34 : entry false policyW503k11h11 11 11 48348 44689 3 884529 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_35 : entry false policyW503k11h11 11 11 44689 41363 3 850593 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_36 : entry false policyW503k11h11 11 11 41363 38453 3 818517 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_37 : entry false policyW503k11h11 11 11 38453 36182 3 789379 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_38 : entry false policyW503k11h11 11 11 36182 34075 3 765865 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_39 : entry false policyW503k11h11 11 11 34075 32419 3 743379 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_40 : entry false policyW503k11h11 11 11 32419 30709 3 725213 0 189870 = true := by
  decide +kernel

private theorem partW503k11h11_42 : entry false policyW503k11h11 11 11 30709 26058 3 705961 0 31715 = true := by
  decide +kernel

private theorem partW503k11h11_43 : entry false policyW503k11h11 11 11 26058 23234 3 650701 0 31715 = true := by
  decide +kernel

private theorem partW503k11h11_44 : entry false policyW503k11h11 11 11 23234 21450 3 614711 0 31715 = true := by
  decide +kernel

private theorem partW503k11h11_46 : entry false policyW503k11h11 11 11 21450 19033 3 590835 0 15857 = true := by
  decide +kernel

private theorem partW503k11h11_48 : entry false policyW503k11h11 11 11 19033 17012 3 556843 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_49 : entry false policyW503k11h11 11 11 17012 15746 3 526723 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_50 : entry false policyW503k11h11 11 11 15746 14987 3 506935 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_51 : entry false policyW503k11h11 11 11 14987 14507 3 494687 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_52 : entry false policyW503k11h11 11 11 14507 14276 3 486783 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_53 : entry false policyW503k11h11 11 11 14276 14169 3 482931 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_54 : entry false policyW503k11h11 11 11 14169 14107 3 481137 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_55 : entry false policyW503k11h11 11 11 14107 14026 3 480093 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_56 : entry false policyW503k11h11 11 11 14026 13996 3 478727 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_57 : entry false policyW503k11h11 11 11 13996 13980 3 478221 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_58 : entry false policyW503k11h11 11 11 13980 13974 3 477951 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_59 : entry false policyW503k11h11 11 11 13974 13972 3 477849 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_60 : entry false policyW503k11h11 11 11 13972 13971 3 477815 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_61 : entry false policyW503k11h11 11 11 13971 13970 3 477797 0 7928 = true := by
  decide +kernel

private theorem partW503k11h11_63 : entry false policyW503k11h11 11 11 13970 13483 4 477781 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_64 : entry false policyW503k11h11 11 11 13483 12781 4 469467 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_65 : entry false policyW503k11h11 11 11 12781 11919 4 457215 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_66 : entry false policyW503k11h11 11 11 11919 10787 4 441699 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_67 : entry false policyW503k11h11 11 11 10787 8603 3 1131487551928 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_68 : entry false policyW503k11h11 11 11 8603 359 3 1142909518918 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_69 : entry false policyW503k11h11 11 11 359 0 2 80790 0 3964 = true := by
  decide +kernel

private theorem partW503k11h11_70 : entry false policyW503k11h11 11 11 13970 12837 4 450961 3964 7928 = true := by
  decide +kernel

private theorem partW503k11h11_71 : entry false policyW503k11h11 11 11 12837 11296 4 429755 3964 7928 = true := by
  decide +kernel

private theorem partW503k11h11_72 : entry false policyW503k11h11 11 11 11296 7454 3 1112559511604 3964 7928 = true := by
  decide +kernel

private theorem partW503k11h11_73 : entry false policyW503k11h11 11 11 7454 0 2 1177731486658 3964 7928 = true := by
  decide +kernel

private theorem chainW503k11h11_62 : ChainAt false policyW503k11h11 11 11 13970 0 7928 :=
  ChainAt.split (mid:=3964) (ChainAt.cons partW503k11h11_63 (ChainAt.cons partW503k11h11_64 (ChainAt.cons partW503k11h11_65 (ChainAt.cons partW503k11h11_66 (ChainAt.cons partW503k11h11_67 (ChainAt.cons partW503k11h11_68 (ChainAt.endAt partW503k11h11_69))))))) (ChainAt.cons partW503k11h11_70 (ChainAt.cons partW503k11h11_71 (ChainAt.cons partW503k11h11_72 (ChainAt.endAt partW503k11h11_73))))

private theorem chainW503k11h11_55 : ChainAt false policyW503k11h11 11 11 14107 0 7928 :=
  ChainAt.cons partW503k11h11_55 (ChainAt.cons partW503k11h11_56 (ChainAt.cons partW503k11h11_57 (ChainAt.cons partW503k11h11_58 (ChainAt.cons partW503k11h11_59 (ChainAt.cons partW503k11h11_60 (ChainAt.cons partW503k11h11_61 (chainW503k11h11_62)))))))

private theorem partW503k11h11_74 : entry false policyW503k11h11 11 11 19033 16784 3 512137 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_75 : entry false policyW503k11h11 11 11 16784 15314 3 474037 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_76 : entry false policyW503k11h11 11 11 15314 14505 3 447299 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_77 : entry false policyW503k11h11 11 11 14505 13474 4 431841 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_78 : entry false policyW503k11h11 11 11 13474 11857 4 411257 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_79 : entry false policyW503k11h11 11 11 11857 7912 3 1093433470012 7928 15857 = true := by
  decide +kernel

private theorem partW503k11h11_80 : entry false policyW503k11h11 11 11 7912 0 2 272690 7928 15857 = true := by
  decide +kernel

private theorem chainW503k11h11_47 : ChainAt false policyW503k11h11 11 11 19033 0 15857 :=
  ChainAt.split (mid:=7928) (ChainAt.cons partW503k11h11_48 (ChainAt.cons partW503k11h11_49 (ChainAt.cons partW503k11h11_50 (ChainAt.cons partW503k11h11_51 (ChainAt.cons partW503k11h11_52 (ChainAt.cons partW503k11h11_53 (ChainAt.cons partW503k11h11_54 (chainW503k11h11_55)))))))) (ChainAt.cons partW503k11h11_74 (ChainAt.cons partW503k11h11_75 (ChainAt.cons partW503k11h11_76 (ChainAt.cons partW503k11h11_77 (ChainAt.cons partW503k11h11_78 (ChainAt.cons partW503k11h11_79 (ChainAt.endAt partW503k11h11_80)))))))

private theorem partW503k11h11_81 : entry false policyW503k11h11 11 11 21450 17993 3 502923 15857 31715 = true := by
  decide +kernel

private theorem partW503k11h11_82 : entry false policyW503k11h11 11 11 17993 15760 3 439255 15857 31715 = true := by
  decide +kernel

private theorem partW503k11h11_83 : entry false policyW503k11h11 11 11 15760 13039 4 392117 15857 31715 = true := by
  decide +kernel

private theorem partW503k11h11_84 : entry false policyW503k11h11 11 11 13039 6829 3 1055073379492 15857 31715 = true := by
  decide +kernel

private theorem chainW503k11h11_85 : ChainAt false policyW503k11h11 11 11 6829 15857 31715 :=
  ChainAt.close (by decide +kernel : min 31715 (Maple.exteriorCost 6829) < 15857)

private theorem chainW503k11h11_45 : ChainAt false policyW503k11h11 11 11 21450 0 31715 :=
  ChainAt.split (mid:=15857) (ChainAt.cons partW503k11h11_46 (chainW503k11h11_47)) (ChainAt.cons partW503k11h11_81 (ChainAt.cons partW503k11h11_82 (ChainAt.cons partW503k11h11_83 (ChainAt.cons partW503k11h11_84 (chainW503k11h11_85)))))

private theorem partW503k11h11_86 : entry false policyW503k11h11 11 11 30709 24096 3 560009 31715 189870 = true := by
  decide +kernel

private theorem partW503k11h11_87 : entry false policyW503k11h11 11 11 24096 17788 3 436995 31715 189870 = true := by
  decide +kernel

private theorem partW503k11h11_88 : entry false policyW503k11h11 11 11 17788 6281 4 255277 31715 189870 = true := by
  decide +kernel

private theorem chainW503k11h11_89 : ChainAt false policyW503k11h11 11 11 6281 31715 189870 :=
  ChainAt.close (by decide +kernel : min 189870 (Maple.exteriorCost 6281) < 31715)

private theorem chainW503k11h11_41 : ChainAt false policyW503k11h11 11 11 30709 0 189870 :=
  ChainAt.split (mid:=31715) (ChainAt.cons partW503k11h11_42 (ChainAt.cons partW503k11h11_43 (ChainAt.cons partW503k11h11_44 (chainW503k11h11_45)))) (ChainAt.cons partW503k11h11_86 (ChainAt.cons partW503k11h11_87 (ChainAt.cons partW503k11h11_88 (chainW503k11h11_89))))

private theorem chainW503k11h11_27 : ChainAt false policyW503k11h11 11 11 79529 0 189870 :=
  ChainAt.cons partW503k11h11_27 (ChainAt.cons partW503k11h11_28 (ChainAt.cons partW503k11h11_29 (ChainAt.cons partW503k11h11_30 (ChainAt.cons partW503k11h11_31 (ChainAt.cons partW503k11h11_32 (ChainAt.cons partW503k11h11_33 (ChainAt.cons partW503k11h11_34 (ChainAt.cons partW503k11h11_35 (ChainAt.cons partW503k11h11_36 (ChainAt.cons partW503k11h11_37 (ChainAt.cons partW503k11h11_38 (ChainAt.cons partW503k11h11_39 (ChainAt.cons partW503k11h11_40 (chainW503k11h11_41))))))))))))))

private theorem partW503k11h11_90 : entry false policyW503k11h11 11 11 153819 126805 2 1427021 189870 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_91 : entry false policyW503k11h11 11 11 126805 103372 2 1193521 189870 1000000 = true := by
  decide +kernel

private theorem partW503k11h11_92 : entry false policyW503k11h11 11 11 103372 72771 3 913131 189870 1000000 = true := by
  decide +kernel

private theorem chainW503k11h11_93 : ChainAt false policyW503k11h11 11 11 72771 189870 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 72771) < 189870)

private theorem chainW503k11h11_15 : ChainAt false policyW503k11h11 11 11 153819 0 1000000 :=
  ChainAt.split (mid:=189870) (ChainAt.cons partW503k11h11_16 (ChainAt.cons partW503k11h11_17 (ChainAt.cons partW503k11h11_18 (ChainAt.cons partW503k11h11_19 (ChainAt.cons partW503k11h11_20 (ChainAt.cons partW503k11h11_21 (ChainAt.cons partW503k11h11_22 (ChainAt.cons partW503k11h11_23 (ChainAt.cons partW503k11h11_24 (ChainAt.cons partW503k11h11_25 (ChainAt.cons partW503k11h11_26 (chainW503k11h11_27)))))))))))) (ChainAt.cons partW503k11h11_90 (ChainAt.cons partW503k11h11_91 (ChainAt.cons partW503k11h11_92 (chainW503k11h11_93))))

private theorem chainW503k11h11_13 : ChainAt false policyW503k11h11 11 11 158110 0 1000000 :=
  ChainAt.cons partW503k11h11_13 (ChainAt.cons partW503k11h11_14 (chainW503k11h11_15))

private theorem coverW503k11h11 : Covers false policyW503k11h11 11 11 :=
  ChainAt.cons partW503k11h11_0 (ChainAt.cons partW503k11h11_1 (ChainAt.cons partW503k11h11_2 (ChainAt.cons partW503k11h11_3 (ChainAt.cons partW503k11h11_4 (ChainAt.cons partW503k11h11_5 (ChainAt.cons partW503k11h11_6 (ChainAt.cons partW503k11h11_7 (ChainAt.cons partW503k11h11_8 (ChainAt.cons partW503k11h11_9 (ChainAt.cons partW503k11h11_10 (ChainAt.cons partW503k11h11_11 (ChainAt.cons partW503k11h11_12 (chainW503k11h11_13)))))))))))))

theorem rangeW503k11h11 : Section false 503 504 11 11 :=
  section_of (N:=503) (M:=504) (k:=11) (H:=11) (p:=8467) (u:=94332) (P:=21999) coverW503k11h11 tollW503k11h11 gainW503k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
