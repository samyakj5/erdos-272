module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k12h13 : Mid.Policy := ⟨632, 689, 8, 5, 8496, 92899, false⟩

private theorem gainW632k12h13 : WorstPoint.Gram.checkGain false 12 24215 632 58 = true := by
  decide +kernel

private theorem tollW632k12h13 : WorstPoint.hitToll policyW632k12h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k12h13_0 : entry false policyW632k12h13 12 13 254000 142151 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_1 : entry false policyW632k12h13 12 13 142151 116890 2 1511319 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_2 : entry false policyW632k12h13 12 13 116890 99526 2 1370769 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_3 : entry false policyW632k12h13 12 13 99526 89740 2 1265111 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_4 : entry false policyW632k12h13 12 13 89740 83802 3 1201467 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_5 : entry false policyW632k12h13 12 13 83802 78775 3 1161145 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_6 : entry false policyW632k12h13 12 13 78775 74350 3 1125877 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_7 : entry false policyW632k12h13 12 13 74350 70413 3 1093889 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_8 : entry false policyW632k12h13 12 13 70413 66993 3 1064619 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_9 : entry false policyW632k12h13 12 13 66993 64185 3 1038523 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_10 : entry false policyW632k12h13 12 13 64185 61347 3 1016593 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_11 : entry false policyW632k12h13 12 13 61347 59024 3 993935 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_12 : entry false policyW632k12h13 12 13 59024 56794 3 974997 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_13 : entry false policyW632k12h13 12 13 56794 54818 3 956461 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_14 : entry false policyW632k12h13 12 13 54818 52993 3 939731 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_15 : entry false policyW632k12h13 12 13 52993 51406 3 924011 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_16 : entry false policyW632k12h13 12 13 51406 49988 3 910117 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_17 : entry false policyW632k12h13 12 13 49988 48769 3 897521 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_18 : entry false policyW632k12h13 12 13 48769 47735 3 886551 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_19 : entry false policyW632k12h13 12 13 47735 46770 3 877135 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_20 : entry false policyW632k12h13 12 13 46770 46008 3 868257 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_21 : entry false policyW632k12h13 12 13 46008 45347 3 861181 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_22 : entry false policyW632k12h13 12 13 45347 44742 3 854995 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_23 : entry false policyW632k12h13 12 13 44742 44142 3 849295 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_24 : entry false policyW632k12h13 12 13 44142 43632 3 843601 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_25 : entry false policyW632k12h13 12 13 43632 43200 3 838733 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_26 : entry false policyW632k12h13 12 13 43200 42803 3 834587 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_27 : entry false policyW632k12h13 12 13 42803 42465 3 830757 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_28 : entry false policyW632k12h13 12 13 42465 42173 3 827483 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_29 : entry false policyW632k12h13 12 13 42173 41931 3 824645 0 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_31 : entry false policyW632k12h13 12 13 41931 38406 3 822285 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_32 : entry false policyW632k12h13 12 13 38406 35815 3 787099 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_33 : entry false policyW632k12h13 12 13 35815 33885 3 760197 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_34 : entry false policyW632k12h13 12 13 33885 32364 3 739517 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_35 : entry false policyW632k12h13 12 13 32364 31287 3 722801 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_36 : entry false policyW632k12h13 12 13 31287 30390 3 710727 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_37 : entry false policyW632k12h13 12 13 30390 29752 3 700511 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_38 : entry false policyW632k12h13 12 13 29752 29282 3 693153 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_39 : entry false policyW632k12h13 12 13 29282 28892 3 687681 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_40 : entry false policyW632k12h13 12 13 28892 28596 3 683107 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_41 : entry false policyW632k12h13 12 13 28596 28358 3 679617 0 43854 = true := by
  decide +kernel

private theorem partW632k12h13_43 : entry false policyW632k12h13 12 13 28358 26483 3 676795 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_44 : entry false policyW632k12h13 12 13 26483 24984 3 654145 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_45 : entry false policyW632k12h13 12 13 24984 23886 3 635455 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_46 : entry false policyW632k12h13 12 13 23886 22977 3 621405 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_47 : entry false policyW632k12h13 12 13 22977 22268 3 609529 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_48 : entry false policyW632k12h13 12 13 22268 21713 3 600101 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_49 : entry false policyW632k12h13 12 13 21713 21278 3 592615 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_50 : entry false policyW632k12h13 12 13 21278 20928 3 586681 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_51 : entry false policyW632k12h13 12 13 20928 20658 3 581863 0 21927 = true := by
  decide +kernel

private theorem partW632k12h13_53 : entry false policyW632k12h13 12 13 20658 19611 3 578117 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_54 : entry false policyW632k12h13 12 13 19611 18782 3 563359 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_55 : entry false policyW632k12h13 12 13 18782 18094 3 551391 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_56 : entry false policyW632k12h13 12 13 18094 17483 4 541257 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_57 : entry false policyW632k12h13 12 13 17483 16642 4 532095 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_58 : entry false policyW632k12h13 12 13 16642 15491 4 519217 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_59 : entry false policyW632k12h13 12 13 15491 13898 4 501053 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_60 : entry false policyW632k12h13 12 13 13898 11626 4 474761 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_61 : entry false policyW632k12h13 12 13 11626 8486 4 434497 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_62 : entry false policyW632k12h13 12 13 8486 4247 4 371679 0 10963 = true := by
  decide +kernel

private theorem partW632k12h13_63 : entry false policyW632k12h13 12 13 4247 0 2 263878 0 10963 = true := by
  decide +kernel

private theorem chainW632k12h13_55 : ChainAt false policyW632k12h13 12 13 18782 0 10963 :=
  ChainAt.cons partW632k12h13_55 (ChainAt.cons partW632k12h13_56 (ChainAt.cons partW632k12h13_57 (ChainAt.cons partW632k12h13_58 (ChainAt.cons partW632k12h13_59 (ChainAt.cons partW632k12h13_60 (ChainAt.cons partW632k12h13_61 (ChainAt.cons partW632k12h13_62 (ChainAt.endAt partW632k12h13_63))))))))

private theorem partW632k12h13_64 : entry false policyW632k12h13 12 13 20658 19237 3 518387 10963 21927 = true := by
  decide +kernel

private theorem partW632k12h13_65 : entry false policyW632k12h13 12 13 19237 17450 4 494775 10963 21927 = true := by
  decide +kernel

private theorem partW632k12h13_66 : entry false policyW632k12h13 12 13 17450 14788 4 463279 10963 21927 = true := by
  decide +kernel

private theorem partW632k12h13_67 : entry false policyW632k12h13 12 13 14788 10699 4 411631 10963 21927 = true := by
  decide +kernel

private theorem partW632k12h13_68 : entry false policyW632k12h13 12 13 10699 4766 4 314887 10963 21927 = true := by
  decide +kernel

private theorem chainW632k12h13_69 : ChainAt false policyW632k12h13 12 13 4766 10963 21927 :=
  ChainAt.close (by decide +kernel : min 21927 (Maple.exteriorCost 4766) < 10963)

private theorem chainW632k12h13_66 : ChainAt false policyW632k12h13 12 13 17450 10963 21927 :=
  ChainAt.cons partW632k12h13_66 (ChainAt.cons partW632k12h13_67 (ChainAt.cons partW632k12h13_68 (chainW632k12h13_69)))

private theorem chainW632k12h13_52 : ChainAt false policyW632k12h13 12 13 20658 0 21927 :=
  ChainAt.split (mid:=10963) (ChainAt.cons partW632k12h13_53 (ChainAt.cons partW632k12h13_54 (chainW632k12h13_55))) (ChainAt.cons partW632k12h13_64 (ChainAt.cons partW632k12h13_65 (chainW632k12h13_66)))

private theorem partW632k12h13_70 : entry false policyW632k12h13 12 13 28358 25999 3 576429 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_71 : entry false policyW632k12h13 12 13 25999 23915 3 539489 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_72 : entry false policyW632k12h13 12 13 23915 22144 3 504383 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_73 : entry false policyW632k12h13 12 13 22144 20479 4 472275 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_74 : entry false policyW632k12h13 12 13 20479 17591 4 439703 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_75 : entry false policyW632k12h13 12 13 17591 11982 4 375633 21927 43854 = true := by
  decide +kernel

private theorem partW632k12h13_76 : entry false policyW632k12h13 12 13 11982 859 4 182035 21927 43854 = true := by
  decide +kernel

private theorem chainW632k12h13_77 : ChainAt false policyW632k12h13 12 13 859 21927 43854 :=
  ChainAt.close (by decide +kernel : min 43854 (Maple.exteriorCost 859) < 21927)

private theorem chainW632k12h13_42 : ChainAt false policyW632k12h13 12 13 28358 0 43854 :=
  ChainAt.split (mid:=21927) (ChainAt.cons partW632k12h13_43 (ChainAt.cons partW632k12h13_44 (ChainAt.cons partW632k12h13_45 (ChainAt.cons partW632k12h13_46 (ChainAt.cons partW632k12h13_47 (ChainAt.cons partW632k12h13_48 (ChainAt.cons partW632k12h13_49 (ChainAt.cons partW632k12h13_50 (ChainAt.cons partW632k12h13_51 (chainW632k12h13_52)))))))))) (ChainAt.cons partW632k12h13_70 (ChainAt.cons partW632k12h13_71 (ChainAt.cons partW632k12h13_72 (ChainAt.cons partW632k12h13_73 (ChainAt.cons partW632k12h13_74 (ChainAt.cons partW632k12h13_75 (ChainAt.cons partW632k12h13_76 (chainW632k12h13_77))))))))

private theorem chainW632k12h13_41 : ChainAt false policyW632k12h13 12 13 28596 0 43854 :=
  ChainAt.cons partW632k12h13_41 (chainW632k12h13_42)

private theorem partW632k12h13_78 : entry false policyW632k12h13 12 13 41931 37816 3 663411 43854 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_79 : entry false policyW632k12h13 12 13 37816 33572 3 602687 43854 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_80 : entry false policyW632k12h13 12 13 33572 29002 3 531379 43854 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_81 : entry false policyW632k12h13 12 13 29002 23677 3 438607 43854 1000000 = true := by
  decide +kernel

private theorem partW632k12h13_82 : entry false policyW632k12h13 12 13 23677 11784 4 279835 43854 1000000 = true := by
  decide +kernel

private theorem chainW632k12h13_83 : ChainAt false policyW632k12h13 12 13 11784 43854 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 11784) < 43854)

private theorem chainW632k12h13_30 : ChainAt false policyW632k12h13 12 13 41931 0 1000000 :=
  ChainAt.split (mid:=43854) (ChainAt.cons partW632k12h13_31 (ChainAt.cons partW632k12h13_32 (ChainAt.cons partW632k12h13_33 (ChainAt.cons partW632k12h13_34 (ChainAt.cons partW632k12h13_35 (ChainAt.cons partW632k12h13_36 (ChainAt.cons partW632k12h13_37 (ChainAt.cons partW632k12h13_38 (ChainAt.cons partW632k12h13_39 (ChainAt.cons partW632k12h13_40 (chainW632k12h13_41))))))))))) (ChainAt.cons partW632k12h13_78 (ChainAt.cons partW632k12h13_79 (ChainAt.cons partW632k12h13_80 (ChainAt.cons partW632k12h13_81 (ChainAt.cons partW632k12h13_82 (chainW632k12h13_83))))))

private theorem chainW632k12h13_27 : ChainAt false policyW632k12h13 12 13 42803 0 1000000 :=
  ChainAt.cons partW632k12h13_27 (ChainAt.cons partW632k12h13_28 (ChainAt.cons partW632k12h13_29 (chainW632k12h13_30)))

private theorem chainW632k12h13_13 : ChainAt false policyW632k12h13 12 13 56794 0 1000000 :=
  ChainAt.cons partW632k12h13_13 (ChainAt.cons partW632k12h13_14 (ChainAt.cons partW632k12h13_15 (ChainAt.cons partW632k12h13_16 (ChainAt.cons partW632k12h13_17 (ChainAt.cons partW632k12h13_18 (ChainAt.cons partW632k12h13_19 (ChainAt.cons partW632k12h13_20 (ChainAt.cons partW632k12h13_21 (ChainAt.cons partW632k12h13_22 (ChainAt.cons partW632k12h13_23 (ChainAt.cons partW632k12h13_24 (ChainAt.cons partW632k12h13_25 (ChainAt.cons partW632k12h13_26 (chainW632k12h13_27))))))))))))))

private theorem coverW632k12h13 : Covers false policyW632k12h13 12 13 :=
  ChainAt.cons partW632k12h13_0 (ChainAt.cons partW632k12h13_1 (ChainAt.cons partW632k12h13_2 (ChainAt.cons partW632k12h13_3 (ChainAt.cons partW632k12h13_4 (ChainAt.cons partW632k12h13_5 (ChainAt.cons partW632k12h13_6 (ChainAt.cons partW632k12h13_7 (ChainAt.cons partW632k12h13_8 (ChainAt.cons partW632k12h13_9 (ChainAt.cons partW632k12h13_10 (ChainAt.cons partW632k12h13_11 (ChainAt.cons partW632k12h13_12 (chainW632k12h13_13)))))))))))))

theorem rangeW632k12h13 : Section false 632 689 12 13 :=
  section_of (p:=8496) (u:=92899) (P:=24215) coverW632k12h13 tollW632k12h13 gainW632k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
