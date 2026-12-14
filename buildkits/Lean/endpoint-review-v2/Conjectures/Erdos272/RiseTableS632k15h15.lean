module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k15h15 : Mid.Policy := ⟨632, 689, 8, 5, 9598, 97591, false⟩

private theorem gainS632k15h15 : WorstPoint.Gram.checkGain true 15 37147 632 58 = true := by
  decide +kernel

private theorem tollS632k15h15 : WorstPoint.hitToll policyS632k15h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k15h15_0 : entry true policyS632k15h15 15 15 254000 147245 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_1 : entry true policyS632k15h15 15 15 147245 122158 3 1538103 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_2 : entry true policyS632k15h15 15 15 122158 104371 3 1401247 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_3 : entry true policyS632k15h15 15 15 104371 90432 4 1295463 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_4 : entry true policyS632k15h15 15 15 90432 79976 4 1206079 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_5 : entry true policyS632k15h15 15 15 79976 72055 4 1134403 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_6 : entry true policyS632k15h15 15 15 72055 65629 4 1076925 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_7 : entry true policyS632k15h15 15 15 65629 60859 4 1027929 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_8 : entry true policyS632k15h15 15 15 60859 57303 4 989987 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_9 : entry true policyS632k15h15 15 15 57303 54607 4 960723 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_10 : entry true policyS632k15h15 15 15 54607 52511 4 937927 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_11 : entry true policyS632k15h15 15 15 52511 50862 4 919813 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_12 : entry true policyS632k15h15 15 15 50862 49614 4 905307 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_13 : entry true policyS632k15h15 15 15 49614 48642 4 894171 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_14 : entry true policyS632k15h15 15 15 48642 47817 4 885399 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_15 : entry true policyS632k15h15 15 15 47817 47116 4 877885 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_16 : entry true policyS632k15h15 15 15 47116 46612 4 871451 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_17 : entry true policyS632k15h15 15 15 46612 46242 4 866795 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_18 : entry true policyS632k15h15 15 15 46242 45954 4 863361 0 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_20 : entry true policyS632k15h15 15 15 45954 42702 4 860677 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_21 : entry true policyS632k15h15 15 15 42702 40494 4 829781 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_22 : entry true policyS632k15h15 15 15 40494 39063 4 808127 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_23 : entry true policyS632k15h15 15 15 39063 38172 4 793777 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_24 : entry true policyS632k15h15 15 15 38172 37442 4 784709 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_25 : entry true policyS632k15h15 15 15 37442 36948 4 777199 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_26 : entry true policyS632k15h15 15 15 36948 36645 4 772077 0 48286 = true := by
  decide +kernel

private theorem partS632k15h15_28 : entry true policyS632k15h15 15 15 36645 34909 4 768917 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_29 : entry true policyS632k15h15 15 15 34909 33775 4 750561 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_30 : entry true policyS632k15h15 15 15 33775 32928 4 738321 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_31 : entry true policyS632k15h15 15 15 32928 32387 4 729045 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_32 : entry true policyS632k15h15 15 15 32387 32036 4 723057 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_33 : entry true policyS632k15h15 15 15 32036 31763 4 719147 0 24143 = true := by
  decide +kernel

private theorem partS632k15h15_35 : entry true policyS632k15h15 15 15 31763 30837 4 716089 0 12071 = true := by
  decide +kernel

private theorem partS632k15h15_36 : entry true policyS632k15h15 15 15 30837 28949 4 705620 0 12071 = true := by
  decide +kernel

private theorem partS632k15h15_37 : entry true policyS632k15h15 15 15 28949 24556 4 683778 0 12071 = true := by
  decide +kernel

private theorem partS632k15h15_38 : entry true policyS632k15h15 15 15 24556 14177 4 630016 0 12071 = true := by
  decide +kernel

private theorem partS632k15h15_39 : entry true policyS632k15h15 15 15 14177 0 2 479470 0 12071 = true := by
  decide +kernel

private theorem partS632k15h15_40 : entry true policyS632k15h15 15 15 31763 29705 4 669388 12071 24143 = true := by
  decide +kernel

private theorem partS632k15h15_41 : entry true policyS632k15h15 15 15 29705 24875 4 643212 12071 24143 = true := by
  decide +kernel

private theorem partS632k15h15_42 : entry true policyS632k15h15 15 15 24875 13334 4 576902 12071 24143 = true := by
  decide +kernel

private theorem partS632k15h15_43 : entry true policyS632k15h15 15 15 13334 0 2 369920 12071 24143 = true := by
  decide +kernel

private theorem chainS632k15h15_34 : ChainAt true policyS632k15h15 15 15 31763 0 24143 :=
  ChainAt.split (mid:=12071) (ChainAt.cons partS632k15h15_35 (ChainAt.cons partS632k15h15_36 (ChainAt.cons partS632k15h15_37 (ChainAt.cons partS632k15h15_38 (ChainAt.endAt partS632k15h15_39))))) (ChainAt.cons partS632k15h15_40 (ChainAt.cons partS632k15h15_41 (ChainAt.cons partS632k15h15_42 (ChainAt.endAt partS632k15h15_43))))

private theorem partS632k15h15_44 : entry true policyS632k15h15 15 15 36645 34380 4 680381 24143 48286 = true := by
  decide +kernel

private theorem partS632k15h15_45 : entry true policyS632k15h15 15 15 34380 32762 4 650877 24143 48286 = true := by
  decide +kernel

private theorem partS632k15h15_46 : entry true policyS632k15h15 15 15 32762 31096 4 628878 24143 48286 = true := by
  decide +kernel

private theorem partS632k15h15_47 : entry true policyS632k15h15 15 15 31096 27167 4 605314 24143 48286 = true := by
  decide +kernel

private theorem partS632k15h15_48 : entry true policyS632k15h15 15 15 27167 17720 4 545308 24143 48286 = true := by
  decide +kernel

private theorem partS632k15h15_49 : entry true policyS632k15h15 15 15 17720 0 3 355966 24143 48286 = true := by
  decide +kernel

private theorem chainS632k15h15_27 : ChainAt true policyS632k15h15 15 15 36645 0 48286 :=
  ChainAt.split (mid:=24143) (ChainAt.cons partS632k15h15_28 (ChainAt.cons partS632k15h15_29 (ChainAt.cons partS632k15h15_30 (ChainAt.cons partS632k15h15_31 (ChainAt.cons partS632k15h15_32 (ChainAt.cons partS632k15h15_33 (chainS632k15h15_34))))))) (ChainAt.cons partS632k15h15_44 (ChainAt.cons partS632k15h15_45 (ChainAt.cons partS632k15h15_46 (ChainAt.cons partS632k15h15_47 (ChainAt.cons partS632k15h15_48 (ChainAt.endAt partS632k15h15_49))))))

private theorem partS632k15h15_50 : entry true policyS632k15h15 15 15 45954 41659 4 698357 48286 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_51 : entry true policyS632k15h15 15 15 41659 37700 4 637903 48286 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_52 : entry true policyS632k15h15 15 15 37700 33583 5 575419 48286 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_53 : entry true policyS632k15h15 15 15 33583 27577 5 500231 48286 1000000 = true := by
  decide +kernel

private theorem partS632k15h15_54 : entry true policyS632k15h15 15 15 27577 12221 4 353288 48286 1000000 = true := by
  decide +kernel

private theorem chainS632k15h15_55 : ChainAt true policyS632k15h15 15 15 12221 48286 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12221) < 48286)

private theorem chainS632k15h15_19 : ChainAt true policyS632k15h15 15 15 45954 0 1000000 :=
  ChainAt.split (mid:=48286) (ChainAt.cons partS632k15h15_20 (ChainAt.cons partS632k15h15_21 (ChainAt.cons partS632k15h15_22 (ChainAt.cons partS632k15h15_23 (ChainAt.cons partS632k15h15_24 (ChainAt.cons partS632k15h15_25 (ChainAt.cons partS632k15h15_26 (chainS632k15h15_27)))))))) (ChainAt.cons partS632k15h15_50 (ChainAt.cons partS632k15h15_51 (ChainAt.cons partS632k15h15_52 (ChainAt.cons partS632k15h15_53 (ChainAt.cons partS632k15h15_54 (chainS632k15h15_55))))))

private theorem chainS632k15h15_13 : ChainAt true policyS632k15h15 15 15 49614 0 1000000 :=
  ChainAt.cons partS632k15h15_13 (ChainAt.cons partS632k15h15_14 (ChainAt.cons partS632k15h15_15 (ChainAt.cons partS632k15h15_16 (ChainAt.cons partS632k15h15_17 (ChainAt.cons partS632k15h15_18 (chainS632k15h15_19))))))

private theorem coverS632k15h15 : Covers true policyS632k15h15 15 15 :=
  ChainAt.cons partS632k15h15_0 (ChainAt.cons partS632k15h15_1 (ChainAt.cons partS632k15h15_2 (ChainAt.cons partS632k15h15_3 (ChainAt.cons partS632k15h15_4 (ChainAt.cons partS632k15h15_5 (ChainAt.cons partS632k15h15_6 (ChainAt.cons partS632k15h15_7 (ChainAt.cons partS632k15h15_8 (ChainAt.cons partS632k15h15_9 (ChainAt.cons partS632k15h15_10 (ChainAt.cons partS632k15h15_11 (ChainAt.cons partS632k15h15_12 (chainS632k15h15_13)))))))))))))

theorem rangeS632k15h15 : Section true 632 689 15 15 :=
  section_of (p:=9598) (u:=97591) (P:=37147) coverS632k15h15 tollS632k15h15 gainS632k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
