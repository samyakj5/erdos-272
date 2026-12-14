module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 575 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP575k15h15 : Mid.Policy := ⟨575, 603, 29, 15, 9806, 96424, false⟩

private theorem gainextraP575k15h15 : WorstPoint.Gram.checkGain false 15 30345 575 29 = true := by
  decide +kernel

private theorem tollextraP575k15h15 : WorstPoint.crestToll policyextraP575k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP575k15h15_0 : entry false policyextraP575k15h15 15 15 254000 163328 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_1 : entry false policyextraP575k15h15 15 15 163328 135454 3 1620557 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_2 : entry false policyextraP575k15h15 15 15 135454 121240 3 1476165 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_3 : entry false policyextraP575k15h15 15 15 121240 107513 3 1396783 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_4 : entry false policyextraP575k15h15 15 15 107513 95865 4 1315569 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_5 : entry false policyextraP575k15h15 15 15 95865 86632 4 1242485 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_6 : entry false policyextraP575k15h15 15 15 86632 79275 4 1181335 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_7 : entry false policyextraP575k15h15 15 15 79275 73545 4 1130235 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_8 : entry false policyextraP575k15h15 15 15 73545 69150 4 1088769 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_9 : entry false policyextraP575k15h15 15 15 69150 65844 4 1055857 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_10 : entry false policyextraP575k15h15 15 15 65844 63278 4 1030405 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_11 : entry false policyextraP575k15h15 15 15 63278 61323 4 1010207 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_12 : entry false policyextraP575k15h15 15 15 61323 59782 4 994541 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_13 : entry false policyextraP575k15h15 15 15 59782 58550 4 982017 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_14 : entry false policyextraP575k15h15 15 15 58550 57597 4 971887 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_15 : entry false policyextraP575k15h15 15 15 57597 56909 4 963977 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_16 : entry false policyextraP575k15h15 15 15 56909 56446 4 958227 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_17 : entry false policyextraP575k15h15 15 15 56446 56100 4 954337 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_18 : entry false policyextraP575k15h15 15 15 56100 55622 4 951419 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_19 : entry false policyextraP575k15h15 15 15 55622 55300 4 947375 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_20 : entry false policyextraP575k15h15 15 15 55300 55070 4 944641 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_22 : entry false policyextraP575k15h15 15 15 55070 51098 4 942681 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_23 : entry false policyextraP575k15h15 15 15 51098 48454 4 908197 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_24 : entry false policyextraP575k15h15 15 15 48454 46849 4 884493 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_25 : entry false policyextraP575k15h15 15 15 46849 45774 4 869787 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_26 : entry false policyextraP575k15h15 15 15 45774 45122 4 859797 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_27 : entry false policyextraP575k15h15 15 15 45122 44654 4 853679 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_28 : entry false policyextraP575k15h15 15 15 44654 44408 4 849261 0 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_30 : entry false policyextraP575k15h15 15 15 44408 42232 4 846931 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_31 : entry false policyextraP575k15h15 15 15 42232 40742 4 826019 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_32 : entry false policyextraP575k15h15 15 15 40742 39760 4 811387 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_33 : entry false policyextraP575k15h15 15 15 39760 39095 4 801599 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_34 : entry false policyextraP575k15h15 15 15 39095 38688 4 794901 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_35 : entry false policyextraP575k15h15 15 15 38688 38444 4 790773 0 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_37 : entry false policyextraP575k15h15 15 15 38444 37168 4 788287 0 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_38 : entry false policyextraP575k15h15 15 15 37168 36300 4 775163 0 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_39 : entry false policyextraP575k15h15 15 15 36300 35732 4 766105 0 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_40 : entry false policyextraP575k15h15 15 15 35732 35299 4 760119 0 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_41 : entry false policyextraP575k15h15 15 15 35299 35015 4 755523 0 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_43 : entry false policyextraP575k15h15 15 15 35015 34335 4 752493 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_44 : entry false policyextraP575k15h15 15 15 34335 33655 4 947739692928 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_45 : entry false policyextraP575k15h15 15 15 33655 32285 4 950905688716 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_46 : entry false policyextraP575k15h15 15 15 32285 29522 4 957305680026 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_47 : entry false policyextraP575k15h15 15 15 29522 23832 4 970287661566 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_48 : entry false policyextraP575k15h15 15 15 23832 12046 4 997335618840 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_49 : entry false policyextraP575k15h15 15 15 12046 0 2 443018 0 7311 = true := by
  decide +kernel

private theorem partextraP575k15h15_50 : entry false policyextraP575k15h15 15 15 35015 34309 4 727119 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_51 : entry false policyextraP575k15h15 15 15 34309 33504 4 918971638072 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_52 : entry false policyextraP575k15h15 15 15 33504 31869 4 922703632548 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_53 : entry false policyextraP575k15h15 15 15 31869 28565 4 930303620960 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_54 : entry false policyextraP575k15h15 15 15 28565 21743 4 945769595870 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_55 : entry false policyextraP575k15h15 15 15 21743 7401 4 978155534934 7311 14622 = true := by
  decide +kernel

private theorem partextraP575k15h15_56 : entry false policyextraP575k15h15 15 15 7401 0 2 263862 7311 14622 = true := by
  decide +kernel

private theorem chainextraP575k15h15_42 : ChainAt false policyextraP575k15h15 15 15 35015 0 14622 :=
  ChainAt.split (mid:=7311) (ChainAt.cons partextraP575k15h15_43 (ChainAt.cons partextraP575k15h15_44 (ChainAt.cons partextraP575k15h15_45 (ChainAt.cons partextraP575k15h15_46 (ChainAt.cons partextraP575k15h15_47 (ChainAt.cons partextraP575k15h15_48 (ChainAt.endAt partextraP575k15h15_49))))))) (ChainAt.cons partextraP575k15h15_50 (ChainAt.cons partextraP575k15h15_51 (ChainAt.cons partextraP575k15h15_52 (ChainAt.cons partextraP575k15h15_53 (ChainAt.cons partextraP575k15h15_54 (ChainAt.cons partextraP575k15h15_55 (ChainAt.endAt partextraP575k15h15_56)))))))

private theorem chainextraP575k15h15_41 : ChainAt false policyextraP575k15h15 15 15 35299 0 14622 :=
  ChainAt.cons partextraP575k15h15_41 (chainextraP575k15h15_42)

private theorem partextraP575k15h15_57 : entry false policyextraP575k15h15 15 15 38444 37176 4 739633 14622 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_58 : entry false policyextraP575k15h15 15 15 37176 36250 4 725125 14622 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_59 : entry false policyextraP575k15h15 15 15 36250 35619 4 714333 14622 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_60 : entry false policyextraP575k15h15 15 15 35619 35155 4 706881 14622 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_61 : entry false policyextraP575k15h15 15 15 35155 34845 4 701347 14622 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_63 : entry false policyextraP575k15h15 15 15 34845 34092 4 697625 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_64 : entry false policyextraP575k15h15 15 15 34092 32942 4 891201579694 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_65 : entry false policyextraP575k15h15 15 15 32942 30570 4 896509570808 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_66 : entry false policyextraP575k15h15 15 15 30570 25707 4 907505551486 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_67 : entry false policyextraP575k15h15 15 15 25707 15521 4 930271506830 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_68 : entry false policyextraP575k15h15 15 15 15521 0 3 396860 14622 21933 = true := by
  decide +kernel

private theorem partextraP575k15h15_69 : entry false policyextraP575k15h15 15 15 34845 33723 5 667529 21933 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_70 : entry false policyextraP575k15h15 15 15 33723 31982 4 864237517106 21933 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_71 : entry false policyextraP575k15h15 15 15 31982 28435 4 872243501634 21933 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_72 : entry false policyextraP575k15h15 15 15 28435 20993 4 888667467024 21933 29245 = true := by
  decide +kernel

private theorem partextraP575k15h15_73 : entry false policyextraP575k15h15 15 15 20993 5101 4 923647374438 21933 29245 = true := by
  decide +kernel

private theorem chainextraP575k15h15_74 : ChainAt false policyextraP575k15h15 15 15 5101 21933 29245 :=
  ChainAt.close (by decide +kernel : min 29245 (Maple.exteriorCost 5101) < 21933)

private theorem chainextraP575k15h15_62 : ChainAt false policyextraP575k15h15 15 15 34845 14622 29245 :=
  ChainAt.split (mid:=21933) (ChainAt.cons partextraP575k15h15_63 (ChainAt.cons partextraP575k15h15_64 (ChainAt.cons partextraP575k15h15_65 (ChainAt.cons partextraP575k15h15_66 (ChainAt.cons partextraP575k15h15_67 (ChainAt.endAt partextraP575k15h15_68)))))) (ChainAt.cons partextraP575k15h15_69 (ChainAt.cons partextraP575k15h15_70 (ChainAt.cons partextraP575k15h15_71 (ChainAt.cons partextraP575k15h15_72 (ChainAt.cons partextraP575k15h15_73 (chainextraP575k15h15_74))))))

private theorem chainextraP575k15h15_61 : ChainAt false policyextraP575k15h15 15 15 35155 14622 29245 :=
  ChainAt.cons partextraP575k15h15_61 (chainextraP575k15h15_62)

private theorem chainextraP575k15h15_36 : ChainAt false policyextraP575k15h15 15 15 38444 0 29245 :=
  ChainAt.split (mid:=14622) (ChainAt.cons partextraP575k15h15_37 (ChainAt.cons partextraP575k15h15_38 (ChainAt.cons partextraP575k15h15_39 (ChainAt.cons partextraP575k15h15_40 (chainextraP575k15h15_41))))) (ChainAt.cons partextraP575k15h15_57 (ChainAt.cons partextraP575k15h15_58 (ChainAt.cons partextraP575k15h15_59 (ChainAt.cons partextraP575k15h15_60 (chainextraP575k15h15_61)))))

private theorem partextraP575k15h15_75 : entry false policyextraP575k15h15 15 15 44408 42289 4 755305 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_76 : entry false policyextraP575k15h15 15 15 42289 40702 4 730389 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_77 : entry false policyextraP575k15h15 15 15 40702 39584 4 711101 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_78 : entry false policyextraP575k15h15 15 15 39584 38757 4 697161 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_79 : entry false policyextraP575k15h15 15 15 38757 38244 4 686649 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_80 : entry false policyextraP575k15h15 15 15 38244 37897 4 680039 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_81 : entry false policyextraP575k15h15 15 15 37897 37489 4 675527 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_82 : entry false policyextraP575k15h15 15 15 37489 37220 4 670181 29245 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_84 : entry false policyextraP575k15h15 15 15 37220 36005 4 666629 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_85 : entry false policyextraP575k15h15 15 15 36005 35114 4 650319 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_86 : entry false policyextraP575k15h15 15 15 35114 34224 5 638065 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_87 : entry false policyextraP575k15h15 15 15 34224 33386 5 625559 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_88 : entry false policyextraP575k15h15 15 15 33386 32478 5 613525 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_89 : entry false policyextraP575k15h15 15 15 32478 31610 5 600181 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_90 : entry false policyextraP575k15h15 15 15 31610 29858 4 845353432458 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_91 : entry false policyextraP575k15h15 15 15 29858 26306 4 853411413082 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_92 : entry false policyextraP575k15h15 15 15 26306 18810 4 869865368654 29245 43868 = true := by
  decide +kernel

private theorem partextraP575k15h15_93 : entry false policyextraP575k15h15 15 15 18810 0 3 327860 29245 43868 = true := by
  decide +kernel

private theorem chainextraP575k15h15_86 : ChainAt false policyextraP575k15h15 15 15 35114 29245 43868 :=
  ChainAt.cons partextraP575k15h15_86 (ChainAt.cons partextraP575k15h15_87 (ChainAt.cons partextraP575k15h15_88 (ChainAt.cons partextraP575k15h15_89 (ChainAt.cons partextraP575k15h15_90 (ChainAt.cons partextraP575k15h15_91 (ChainAt.cons partextraP575k15h15_92 (ChainAt.endAt partextraP575k15h15_93)))))))

private theorem partextraP575k15h15_94 : entry false policyextraP575k15h15 15 15 37220 34999 5 594007 43868 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_95 : entry false policyextraP575k15h15 15 15 34999 32576 5 557289 43868 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_96 : entry false policyextraP575k15h15 15 15 32576 29975 5 513603 43868 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_97 : entry false policyextraP575k15h15 15 15 29975 25230 4 460998 43868 58491 = true := by
  decide +kernel

private theorem partextraP575k15h15_98 : entry false policyextraP575k15h15 15 15 25230 12404 4 337570 43868 58491 = true := by
  decide +kernel

private theorem chainextraP575k15h15_99 : ChainAt false policyextraP575k15h15 15 15 12404 43868 58491 :=
  ChainAt.close (by decide +kernel : min 58491 (Maple.exteriorCost 12404) < 43868)

private theorem chainextraP575k15h15_96 : ChainAt false policyextraP575k15h15 15 15 32576 43868 58491 :=
  ChainAt.cons partextraP575k15h15_96 (ChainAt.cons partextraP575k15h15_97 (ChainAt.cons partextraP575k15h15_98 (chainextraP575k15h15_99)))

private theorem chainextraP575k15h15_83 : ChainAt false policyextraP575k15h15 15 15 37220 29245 58491 :=
  ChainAt.split (mid:=43868) (ChainAt.cons partextraP575k15h15_84 (ChainAt.cons partextraP575k15h15_85 (chainextraP575k15h15_86))) (ChainAt.cons partextraP575k15h15_94 (ChainAt.cons partextraP575k15h15_95 (chainextraP575k15h15_96)))

private theorem chainextraP575k15h15_29 : ChainAt false policyextraP575k15h15 15 15 44408 0 58491 :=
  ChainAt.split (mid:=29245) (ChainAt.cons partextraP575k15h15_30 (ChainAt.cons partextraP575k15h15_31 (ChainAt.cons partextraP575k15h15_32 (ChainAt.cons partextraP575k15h15_33 (ChainAt.cons partextraP575k15h15_34 (ChainAt.cons partextraP575k15h15_35 (chainextraP575k15h15_36))))))) (ChainAt.cons partextraP575k15h15_75 (ChainAt.cons partextraP575k15h15_76 (ChainAt.cons partextraP575k15h15_77 (ChainAt.cons partextraP575k15h15_78 (ChainAt.cons partextraP575k15h15_79 (ChainAt.cons partextraP575k15h15_80 (ChainAt.cons partextraP575k15h15_81 (ChainAt.cons partextraP575k15h15_82 (chainextraP575k15h15_83)))))))))

private theorem chainextraP575k15h15_27 : ChainAt false policyextraP575k15h15 15 15 45122 0 58491 :=
  ChainAt.cons partextraP575k15h15_27 (ChainAt.cons partextraP575k15h15_28 (chainextraP575k15h15_29))

private theorem partextraP575k15h15_100 : entry false policyextraP575k15h15 15 15 55070 50943 4 774343 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_101 : entry false policyextraP575k15h15 15 15 50943 47314 4 721687 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_102 : entry false policyextraP575k15h15 15 15 47314 44121 4 671239 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_103 : entry false policyextraP575k15h15 15 15 44121 41094 4 622673 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_104 : entry false policyextraP575k15h15 15 15 41094 38128 4 571829 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_105 : entry false policyextraP575k15h15 15 15 38128 34209 5 515705 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_106 : entry false policyextraP575k15h15 15 15 34209 28772 5 426109 58491 1000000 = true := by
  decide +kernel

private theorem partextraP575k15h15_107 : entry false policyextraP575k15h15 15 15 28772 15145 4 744886944028 58491 1000000 = true := by
  decide +kernel

private theorem chainextraP575k15h15_108 : ChainAt false policyextraP575k15h15 15 15 15145 58491 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 15145) < 58491)

private theorem chainextraP575k15h15_105 : ChainAt false policyextraP575k15h15 15 15 38128 58491 1000000 :=
  ChainAt.cons partextraP575k15h15_105 (ChainAt.cons partextraP575k15h15_106 (ChainAt.cons partextraP575k15h15_107 (chainextraP575k15h15_108)))

private theorem chainextraP575k15h15_21 : ChainAt false policyextraP575k15h15 15 15 55070 0 1000000 :=
  ChainAt.split (mid:=58491) (ChainAt.cons partextraP575k15h15_22 (ChainAt.cons partextraP575k15h15_23 (ChainAt.cons partextraP575k15h15_24 (ChainAt.cons partextraP575k15h15_25 (ChainAt.cons partextraP575k15h15_26 (chainextraP575k15h15_27)))))) (ChainAt.cons partextraP575k15h15_100 (ChainAt.cons partextraP575k15h15_101 (ChainAt.cons partextraP575k15h15_102 (ChainAt.cons partextraP575k15h15_103 (ChainAt.cons partextraP575k15h15_104 (chainextraP575k15h15_105))))))

private theorem chainextraP575k15h15_13 : ChainAt false policyextraP575k15h15 15 15 59782 0 1000000 :=
  ChainAt.cons partextraP575k15h15_13 (ChainAt.cons partextraP575k15h15_14 (ChainAt.cons partextraP575k15h15_15 (ChainAt.cons partextraP575k15h15_16 (ChainAt.cons partextraP575k15h15_17 (ChainAt.cons partextraP575k15h15_18 (ChainAt.cons partextraP575k15h15_19 (ChainAt.cons partextraP575k15h15_20 (chainextraP575k15h15_21))))))))

private theorem coverextraP575k15h15 : Covers false policyextraP575k15h15 15 15 :=
  ChainAt.cons partextraP575k15h15_0 (ChainAt.cons partextraP575k15h15_1 (ChainAt.cons partextraP575k15h15_2 (ChainAt.cons partextraP575k15h15_3 (ChainAt.cons partextraP575k15h15_4 (ChainAt.cons partextraP575k15h15_5 (ChainAt.cons partextraP575k15h15_6 (ChainAt.cons partextraP575k15h15_7 (ChainAt.cons partextraP575k15h15_8 (ChainAt.cons partextraP575k15h15_9 (ChainAt.cons partextraP575k15h15_10 (ChainAt.cons partextraP575k15h15_11 (ChainAt.cons partextraP575k15h15_12 (chainextraP575k15h15_13)))))))))))))

theorem rangeextraP575k15h15 : Section false 575 603 15 15 :=
  section_of (k:=15) (H:=15) (N:=575) (M:=603) (p:=9806) (u:=96424) (P:=30345) coverextraP575k15h15 tollextraP575k15h15 gainextraP575k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
