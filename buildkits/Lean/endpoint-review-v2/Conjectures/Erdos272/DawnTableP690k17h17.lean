module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 690 to 714, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP690k17h17 : Mid.Policy := ⟨690, 714, 8, 5, 9016, 97056, false⟩

private theorem gainP690k17h17 : WorstPoint.Gram.checkGain false 17 36776 690 25 = true := by
  decide +kernel

private theorem tollP690k17h17 : WorstPoint.hitToll policyP690k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP690k17h17_0 : entry false policyP690k17h17 17 17 254000 144284 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_1 : entry false policyP690k17h17 17 17 144284 117340 4 1522591 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_2 : entry false policyP690k17h17 17 17 117340 97017 4 1373399 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_3 : entry false policyP690k17h17 17 17 97017 83445 4 1249105 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_4 : entry false policyP690k17h17 17 17 83445 74534 4 1158675 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_5 : entry false policyP690k17h17 17 17 74534 68621 4 1095239 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_6 : entry false policyP690k17h17 17 17 68621 64213 4 1051027 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_7 : entry false policyP690k17h17 17 17 64213 61116 4 1016813 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_8 : entry false policyP690k17h17 17 17 61116 58721 4 992069 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_9 : entry false policyP690k17h17 17 17 58721 57040 4 972499 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_10 : entry false policyP690k17h17 17 17 57040 55848 4 958523 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_11 : entry false policyP690k17h17 17 17 55848 55012 4 948489 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_12 : entry false policyP690k17h17 17 17 55012 54412 4 941387 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_13 : entry false policyP690k17h17 17 17 54412 54020 4 936257 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_14 : entry false policyP690k17h17 17 17 54020 53738 4 932891 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_15 : entry false policyP690k17h17 17 17 53738 53501 4 930461 0 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_17 : entry false policyP690k17h17 17 17 53501 50214 4 928413 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_18 : entry false policyP690k17h17 17 17 50214 48246 4 899541 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_19 : entry false policyP690k17h17 17 17 48246 47076 4 881801 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_20 : entry false policyP690k17h17 17 17 47076 46300 4 871083 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_21 : entry false policyP690k17h17 17 17 46300 45757 4 863899 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_22 : entry false policyP690k17h17 17 17 45757 45448 4 858837 0 56718 = true := by
  decide +kernel

private theorem partP690k17h17_24 : entry false policyP690k17h17 17 17 45448 43635 4 855943 0 28359 = true := by
  decide +kernel

private theorem partP690k17h17_25 : entry false policyP690k17h17 17 17 43635 42535 4 838761 0 28359 = true := by
  decide +kernel

private theorem partP690k17h17_26 : entry false policyP690k17h17 17 17 42535 41810 4 828163 0 28359 = true := by
  decide +kernel

private theorem partP690k17h17_27 : entry false policyP690k17h17 17 17 41810 41371 4 821101 0 28359 = true := by
  decide +kernel

private theorem partP690k17h17_28 : entry false policyP690k17h17 17 17 41371 41088 4 816797 0 28359 = true := by
  decide +kernel

private theorem partP690k17h17_30 : entry false policyP690k17h17 17 17 41088 40012 4 814009 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_31 : entry false policyP690k17h17 17 17 40012 38454 4 803320 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_32 : entry false policyP690k17h17 17 17 38454 35212 4 787588 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_33 : entry false policyP690k17h17 17 17 35212 28329 4 753796 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_34 : entry false policyP690k17h17 17 17 28329 13520 4 676450 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_35 : entry false policyP690k17h17 17 17 13520 0 2 468304 0 14179 = true := by
  decide +kernel

private theorem partP690k17h17_36 : entry false policyP690k17h17 17 17 41088 40265 4 814008 14179 28359 = true := by
  decide +kernel

private theorem partP690k17h17_37 : entry false policyP690k17h17 17 17 40265 38535 4 805846 14179 28359 = true := by
  decide +kernel

private theorem partP690k17h17_38 : entry false policyP690k17h17 17 17 38535 34904 4 788414 14179 28359 = true := by
  decide +kernel

private theorem partP690k17h17_39 : entry false policyP690k17h17 17 17 34904 27226 4 750506 14179 28359 = true := by
  decide +kernel

private theorem partP690k17h17_40 : entry false policyP690k17h17 17 17 27226 10478 4 663214 14179 28359 = true := by
  decide +kernel

private theorem partP690k17h17_41 : entry false policyP690k17h17 17 17 10478 0 2 412650 14179 28359 = true := by
  decide +kernel

private theorem chainP690k17h17_29 : ChainAt false policyP690k17h17 17 17 41088 0 28359 :=
  ChainAt.split (mid:=14179) (ChainAt.cons partP690k17h17_30 (ChainAt.cons partP690k17h17_31 (ChainAt.cons partP690k17h17_32 (ChainAt.cons partP690k17h17_33 (ChainAt.cons partP690k17h17_34 (ChainAt.endAt partP690k17h17_35)))))) (ChainAt.cons partP690k17h17_36 (ChainAt.cons partP690k17h17_37 (ChainAt.cons partP690k17h17_38 (ChainAt.cons partP690k17h17_39 (ChainAt.cons partP690k17h17_40 (ChainAt.endAt partP690k17h17_41))))))

private theorem chainP690k17h17_27 : ChainAt false policyP690k17h17 17 17 41810 0 28359 :=
  ChainAt.cons partP690k17h17_27 (ChainAt.cons partP690k17h17_28 (chainP690k17h17_29))

private theorem partP690k17h17_42 : entry false policyP690k17h17 17 17 45448 44708 4 855943 28359 56718 = true := by
  decide +kernel

private theorem partP690k17h17_43 : entry false policyP690k17h17 17 17 44708 44298 4 848973 28359 56718 = true := by
  decide +kernel

private theorem partP690k17h17_44 : entry false policyP690k17h17 17 17 44298 44004 4 845085 28359 56718 = true := by
  decide +kernel

private theorem partP690k17h17_46 : entry false policyP690k17h17 17 17 44004 42805 4 842287 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_47 : entry false policyP690k17h17 17 17 42805 42002 4 830777 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_48 : entry false policyP690k17h17 17 17 42002 41523 4 822977 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_49 : entry false policyP690k17h17 17 17 41523 40572 4 818288 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_50 : entry false policyP690k17h17 17 17 40572 38587 4 808900 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_51 : entry false policyP690k17h17 17 17 38587 34403 4 788944 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_52 : entry false policyP690k17h17 17 17 34403 25484 4 745122 28359 42538 = true := by
  decide +kernel

private theorem partP690k17h17_53 : entry false policyP690k17h17 17 17 25484 5575 4 641750 28359 42538 = true := by
  decide +kernel

private theorem chainP690k17h17_54 : ChainAt false policyP690k17h17 17 17 5575 28359 42538 :=
  ChainAt.close (by decide +kernel : min 42538 (Maple.exteriorCost 5575) < 28359)

private theorem partP690k17h17_55 : entry false policyP690k17h17 17 17 44004 43073 4 842287 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_56 : entry false policyP690k17h17 17 17 43073 42450 4 833363 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_57 : entry false policyP690k17h17 17 17 42450 41743 4 827336 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_58 : entry false policyP690k17h17 17 17 41743 40274 4 820446 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_59 : entry false policyP690k17h17 17 17 40274 37190 4 805936 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_60 : entry false policyP690k17h17 17 17 37190 30539 4 774590 42538 56718 = true := by
  decide +kernel

private theorem partP690k17h17_61 : entry false policyP690k17h17 17 17 30539 15835 4 702218 42538 56718 = true := by
  decide +kernel

private theorem chainP690k17h17_62 : ChainAt false policyP690k17h17 17 17 15835 42538 56718 :=
  ChainAt.close (by decide +kernel : min 56718 (Maple.exteriorCost 15835) < 42538)

private theorem chainP690k17h17_45 : ChainAt false policyP690k17h17 17 17 44004 28359 56718 :=
  ChainAt.split (mid:=42538) (ChainAt.cons partP690k17h17_46 (ChainAt.cons partP690k17h17_47 (ChainAt.cons partP690k17h17_48 (ChainAt.cons partP690k17h17_49 (ChainAt.cons partP690k17h17_50 (ChainAt.cons partP690k17h17_51 (ChainAt.cons partP690k17h17_52 (ChainAt.cons partP690k17h17_53 (chainP690k17h17_54))))))))) (ChainAt.cons partP690k17h17_55 (ChainAt.cons partP690k17h17_56 (ChainAt.cons partP690k17h17_57 (ChainAt.cons partP690k17h17_58 (ChainAt.cons partP690k17h17_59 (ChainAt.cons partP690k17h17_60 (ChainAt.cons partP690k17h17_61 (chainP690k17h17_62))))))))

private theorem chainP690k17h17_23 : ChainAt false policyP690k17h17 17 17 45448 0 56718 :=
  ChainAt.split (mid:=28359) (ChainAt.cons partP690k17h17_24 (ChainAt.cons partP690k17h17_25 (ChainAt.cons partP690k17h17_26 (chainP690k17h17_27)))) (ChainAt.cons partP690k17h17_42 (ChainAt.cons partP690k17h17_43 (ChainAt.cons partP690k17h17_44 (chainP690k17h17_45))))

private theorem partP690k17h17_63 : entry false policyP690k17h17 17 17 53501 52137 4 928413 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_64 : entry false policyP690k17h17 17 17 52137 50992 4 916543 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_65 : entry false policyP690k17h17 17 17 50992 50173 4 906459 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_66 : entry false policyP690k17h17 17 17 50173 49525 4 899175 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_67 : entry false policyP690k17h17 17 17 49525 49051 4 893371 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_68 : entry false policyP690k17h17 17 17 49051 48684 4 889101 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_69 : entry false policyP690k17h17 17 17 48684 48409 4 885781 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_70 : entry false policyP690k17h17 17 17 48409 48152 4 883283 56718 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_72 : entry false policyP690k17h17 17 17 48152 46647 4 880945 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_73 : entry false policyP690k17h17 17 17 46647 45556 4 867119 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_74 : entry false policyP690k17h17 17 17 45556 44742 4 856957 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_75 : entry false policyP690k17h17 17 17 44742 44220 4 849295 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_76 : entry false policyP690k17h17 17 17 44220 43826 4 844345 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_77 : entry false policyP690k17h17 17 17 43826 43559 4 840589 56718 79084 = true := by
  decide +kernel

private theorem partP690k17h17_79 : entry false policyP690k17h17 17 17 43559 42513 4 838033 56718 67901 = true := by
  decide +kernel

private theorem partP690k17h17_80 : entry false policyP690k17h17 17 17 42513 40646 4 827948 56718 67901 = true := by
  decide +kernel

private theorem partP690k17h17_81 : entry false policyP690k17h17 17 17 40646 36706 4 809636 56718 67901 = true := by
  decide +kernel

private theorem partP690k17h17_82 : entry false policyP690k17h17 17 17 36706 28045 4 769554 56718 67901 = true := by
  decide +kernel

private theorem partP690k17h17_83 : entry false policyP690k17h17 17 17 28045 7351 4 673066 56718 67901 = true := by
  decide +kernel

private theorem chainP690k17h17_84 : ChainAt false policyP690k17h17 17 17 7351 56718 67901 :=
  ChainAt.close (by decide +kernel : min 67901 (Maple.exteriorCost 7351) < 56718)

private theorem partP690k17h17_85 : entry false policyP690k17h17 17 17 43559 41870 4 838032 67901 79084 = true := by
  decide +kernel

private theorem partP690k17h17_86 : entry false policyP690k17h17 17 17 41870 38182 4 821688 67901 79084 = true := by
  decide +kernel

private theorem partP690k17h17_87 : entry false policyP690k17h17 17 17 38182 29913 4 784810 67901 79084 = true := by
  decide +kernel

private theorem chainP690k17h17_88 : ChainAt false policyP690k17h17 17 17 29913 67901 79084 :=
  ChainAt.close (by decide +kernel : min 79084 (Maple.exteriorCost 29913) < 67901)

private theorem chainP690k17h17_78 : ChainAt false policyP690k17h17 17 17 43559 56718 79084 :=
  ChainAt.split (mid:=67901) (ChainAt.cons partP690k17h17_79 (ChainAt.cons partP690k17h17_80 (ChainAt.cons partP690k17h17_81 (ChainAt.cons partP690k17h17_82 (ChainAt.cons partP690k17h17_83 (chainP690k17h17_84)))))) (ChainAt.cons partP690k17h17_85 (ChainAt.cons partP690k17h17_86 (ChainAt.cons partP690k17h17_87 (chainP690k17h17_88))))

private theorem chainP690k17h17_73 : ChainAt false policyP690k17h17 17 17 46647 56718 79084 :=
  ChainAt.cons partP690k17h17_73 (ChainAt.cons partP690k17h17_74 (ChainAt.cons partP690k17h17_75 (ChainAt.cons partP690k17h17_76 (ChainAt.cons partP690k17h17_77 (chainP690k17h17_78)))))

private theorem partP690k17h17_89 : entry false policyP690k17h17 17 17 48152 46096 4 880945 79084 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_90 : entry false policyP690k17h17 17 17 46096 44000 4 862001 79084 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_91 : entry false policyP690k17h17 17 17 44000 41094 5 842249 79084 1000000 = true := by
  decide +kernel

private theorem partP690k17h17_92 : entry false policyP690k17h17 17 17 41094 34380 4 814068 79084 1000000 = true := by
  decide +kernel

private theorem chainP690k17h17_93 : ChainAt false policyP690k17h17 17 17 34380 79084 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34380) < 79084)

private theorem chainP690k17h17_90 : ChainAt false policyP690k17h17 17 17 46096 79084 1000000 :=
  ChainAt.cons partP690k17h17_90 (ChainAt.cons partP690k17h17_91 (ChainAt.cons partP690k17h17_92 (chainP690k17h17_93)))

private theorem chainP690k17h17_71 : ChainAt false policyP690k17h17 17 17 48152 56718 1000000 :=
  ChainAt.split (mid:=79084) (ChainAt.cons partP690k17h17_72 (chainP690k17h17_73)) (ChainAt.cons partP690k17h17_89 (chainP690k17h17_90))

private theorem chainP690k17h17_16 : ChainAt false policyP690k17h17 17 17 53501 0 1000000 :=
  ChainAt.split (mid:=56718) (ChainAt.cons partP690k17h17_17 (ChainAt.cons partP690k17h17_18 (ChainAt.cons partP690k17h17_19 (ChainAt.cons partP690k17h17_20 (ChainAt.cons partP690k17h17_21 (ChainAt.cons partP690k17h17_22 (chainP690k17h17_23))))))) (ChainAt.cons partP690k17h17_63 (ChainAt.cons partP690k17h17_64 (ChainAt.cons partP690k17h17_65 (ChainAt.cons partP690k17h17_66 (ChainAt.cons partP690k17h17_67 (ChainAt.cons partP690k17h17_68 (ChainAt.cons partP690k17h17_69 (ChainAt.cons partP690k17h17_70 (chainP690k17h17_71)))))))))

private theorem chainP690k17h17_13 : ChainAt false policyP690k17h17 17 17 54412 0 1000000 :=
  ChainAt.cons partP690k17h17_13 (ChainAt.cons partP690k17h17_14 (ChainAt.cons partP690k17h17_15 (chainP690k17h17_16)))

private theorem coverP690k17h17 : Covers false policyP690k17h17 17 17 :=
  ChainAt.cons partP690k17h17_0 (ChainAt.cons partP690k17h17_1 (ChainAt.cons partP690k17h17_2 (ChainAt.cons partP690k17h17_3 (ChainAt.cons partP690k17h17_4 (ChainAt.cons partP690k17h17_5 (ChainAt.cons partP690k17h17_6 (ChainAt.cons partP690k17h17_7 (ChainAt.cons partP690k17h17_8 (ChainAt.cons partP690k17h17_9 (ChainAt.cons partP690k17h17_10 (ChainAt.cons partP690k17h17_11 (ChainAt.cons partP690k17h17_12 (chainP690k17h17_13)))))))))))))

theorem rangeP690k17h17 : Section false 690 714 17 17 :=
  section_of (p:=9016) (u:=97056) (P:=36776) coverP690k17h17 tollP690k17h17 gainP690k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
