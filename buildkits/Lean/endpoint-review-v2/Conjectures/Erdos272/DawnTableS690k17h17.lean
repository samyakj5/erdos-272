module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 714, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k17h17 : Mid.Policy := ⟨690, 714, 8, 5, 9222, 99417, false⟩

private theorem gainS690k17h17 : WorstPoint.Gram.checkGain true 17 43520 690 25 = true := by
  decide +kernel

private theorem tollS690k17h17 : WorstPoint.hitToll policyS690k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k17h17_0 : entry true policyS690k17h17 17 17 254000 138509 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_1 : entry true policyS690k17h17 17 17 138509 115490 4 1491873 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_2 : entry true policyS690k17h17 17 17 115490 97379 4 1362555 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_3 : entry true policyS690k17h17 17 17 97379 86107 4 1251427 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_4 : entry true policyS690k17h17 17 17 86107 79359 4 1176961 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_5 : entry true policyS690k17h17 17 17 79359 74997 4 1130031 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_6 : entry true policyS690k17h17 17 17 74997 72444 4 1098625 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_7 : entry true policyS690k17h17 17 17 72444 70851 4 1079819 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_8 : entry true policyS690k17h17 17 17 70851 69552 4 1067917 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_9 : entry true policyS690k17h17 17 17 69552 68717 4 1058111 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_10 : entry true policyS690k17h17 17 17 68717 68246 4 1051759 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_11 : entry true policyS690k17h17 17 17 68246 67967 4 1048159 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_12 : entry true policyS690k17h17 17 17 67967 67735 4 1046021 0 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_14 : entry true policyS690k17h17 17 17 67735 63505 5 1044239 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_15 : entry true policyS690k17h17 17 17 63505 60755 5 1011209 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_16 : entry true policyS690k17h17 17 17 60755 59116 5 989143 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_17 : entry true policyS690k17h17 17 17 59116 58106 5 975753 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_18 : entry true policyS690k17h17 17 17 58106 57432 5 967409 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_19 : entry true policyS690k17h17 17 17 57432 56888 5 961801 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_20 : entry true policyS690k17h17 17 17 56888 56560 5 957251 0 73075 = true := by
  decide +kernel

private theorem partS690k17h17_22 : entry true policyS690k17h17 17 17 56560 54169 5 954495 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_23 : entry true policyS690k17h17 17 17 54169 52596 5 934171 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_24 : entry true policyS690k17h17 17 17 52596 50806 4 920554 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_25 : entry true policyS690k17h17 17 17 50806 47491 4 904808 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_26 : entry true policyS690k17h17 17 17 47491 41280 4 874898 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_27 : entry true policyS690k17h17 17 17 41280 29457 4 815900 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_28 : entry true policyS690k17h17 17 17 29457 6075 4 689722 0 36537 = true := by
  decide +kernel

private theorem partS690k17h17_29 : entry true policyS690k17h17 17 17 6075 0 2 314970 0 36537 = true := by
  decide +kernel

private theorem chainS690k17h17_27 : ChainAt true policyS690k17h17 17 17 41280 0 36537 :=
  ChainAt.cons partS690k17h17_27 (ChainAt.cons partS690k17h17_28 (ChainAt.endAt partS690k17h17_29))

private theorem partS690k17h17_30 : entry true policyS690k17h17 17 17 56560 55520 5 954495 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_31 : entry true policyS690k17h17 17 17 55520 54871 5 945709 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_32 : entry true policyS690k17h17 17 17 54871 54406 5 940185 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_33 : entry true policyS690k17h17 17 17 54406 54093 5 936205 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_34 : entry true policyS690k17h17 17 17 54093 53517 4 933518 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_35 : entry true policyS690k17h17 17 17 53517 52441 4 928550 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_36 : entry true policyS690k17h17 17 17 52441 50414 4 919202 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_37 : entry true policyS690k17h17 17 17 50414 46621 4 901324 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_38 : entry true policyS690k17h17 17 17 46621 39579 4 866876 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_39 : entry true policyS690k17h17 17 17 39579 26143 4 798980 36537 73075 = true := by
  decide +kernel

private theorem partS690k17h17_40 : entry true policyS690k17h17 17 17 26143 0 4 649952 36537 73075 = true := by
  decide +kernel

private theorem chainS690k17h17_35 : ChainAt true policyS690k17h17 17 17 53517 36537 73075 :=
  ChainAt.cons partS690k17h17_35 (ChainAt.cons partS690k17h17_36 (ChainAt.cons partS690k17h17_37 (ChainAt.cons partS690k17h17_38 (ChainAt.cons partS690k17h17_39 (ChainAt.endAt partS690k17h17_40)))))

private theorem chainS690k17h17_21 : ChainAt true policyS690k17h17 17 17 56560 0 73075 :=
  ChainAt.split (mid:=36537) (ChainAt.cons partS690k17h17_22 (ChainAt.cons partS690k17h17_23 (ChainAt.cons partS690k17h17_24 (ChainAt.cons partS690k17h17_25 (ChainAt.cons partS690k17h17_26 (chainS690k17h17_27)))))) (ChainAt.cons partS690k17h17_30 (ChainAt.cons partS690k17h17_31 (ChainAt.cons partS690k17h17_32 (ChainAt.cons partS690k17h17_33 (ChainAt.cons partS690k17h17_34 (chainS690k17h17_35))))))

private theorem partS690k17h17_41 : entry true policyS690k17h17 17 17 67735 66112 5 1044239 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_42 : entry true policyS690k17h17 17 17 66112 64908 5 1031693 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_43 : entry true policyS690k17h17 17 17 64908 63990 5 1022283 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_44 : entry true policyS690k17h17 17 17 63990 62972 5 1015051 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_45 : entry true policyS690k17h17 17 17 62972 62118 5 1006971 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_46 : entry true policyS690k17h17 17 17 62118 61399 5 1000141 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_47 : entry true policyS690k17h17 17 17 61399 60832 5 994355 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_48 : entry true policyS690k17h17 17 17 60832 60388 5 989767 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_49 : entry true policyS690k17h17 17 17 60388 60025 5 986161 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_50 : entry true policyS690k17h17 17 17 60025 59753 5 983203 73075 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_52 : entry true policyS690k17h17 17 17 59753 57889 5 980979 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_53 : entry true policyS690k17h17 17 17 57889 56480 5 965607 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_54 : entry true policyS690k17h17 17 17 56480 55208 5 953823 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_55 : entry true policyS690k17h17 17 17 55208 54254 5 943057 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_56 : entry true policyS690k17h17 17 17 54254 52509 4 934900 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_57 : entry true policyS690k17h17 17 17 52509 49208 4 919794 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_58 : entry true policyS690k17h17 17 17 49208 42983 4 890516 73075 100365 = true := by
  decide +kernel

private theorem partS690k17h17_59 : entry true policyS690k17h17 17 17 42983 30149 4 832494 73075 100365 = true := by
  decide +kernel

private theorem chainS690k17h17_60 : ChainAt true policyS690k17h17 17 17 30149 73075 100365 :=
  ChainAt.close (by decide +kernel : min 100365 (Maple.exteriorCost 30149) < 73075)

private theorem chainS690k17h17_54 : ChainAt true policyS690k17h17 17 17 56480 73075 100365 :=
  ChainAt.cons partS690k17h17_54 (ChainAt.cons partS690k17h17_55 (ChainAt.cons partS690k17h17_56 (ChainAt.cons partS690k17h17_57 (ChainAt.cons partS690k17h17_58 (ChainAt.cons partS690k17h17_59 (chainS690k17h17_60))))))

private theorem partS690k17h17_61 : entry true policyS690k17h17 17 17 59753 57063 5 980979 100365 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_62 : entry true policyS690k17h17 17 17 57063 53968 5 958717 100365 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_63 : entry true policyS690k17h17 17 17 53968 49344 4 932442 100365 1000000 = true := by
  decide +kernel

private theorem partS690k17h17_64 : entry true policyS690k17h17 17 17 49344 38877 4 891742 100365 1000000 = true := by
  decide +kernel

private theorem chainS690k17h17_65 : ChainAt true policyS690k17h17 17 17 38877 100365 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 38877) < 100365)

private theorem chainS690k17h17_63 : ChainAt true policyS690k17h17 17 17 53968 100365 1000000 :=
  ChainAt.cons partS690k17h17_63 (ChainAt.cons partS690k17h17_64 (chainS690k17h17_65))

private theorem chainS690k17h17_51 : ChainAt true policyS690k17h17 17 17 59753 73075 1000000 :=
  ChainAt.split (mid:=100365) (ChainAt.cons partS690k17h17_52 (ChainAt.cons partS690k17h17_53 (chainS690k17h17_54))) (ChainAt.cons partS690k17h17_61 (ChainAt.cons partS690k17h17_62 (chainS690k17h17_63)))

private theorem chainS690k17h17_13 : ChainAt true policyS690k17h17 17 17 67735 0 1000000 :=
  ChainAt.split (mid:=73075) (ChainAt.cons partS690k17h17_14 (ChainAt.cons partS690k17h17_15 (ChainAt.cons partS690k17h17_16 (ChainAt.cons partS690k17h17_17 (ChainAt.cons partS690k17h17_18 (ChainAt.cons partS690k17h17_19 (ChainAt.cons partS690k17h17_20 (chainS690k17h17_21)))))))) (ChainAt.cons partS690k17h17_41 (ChainAt.cons partS690k17h17_42 (ChainAt.cons partS690k17h17_43 (ChainAt.cons partS690k17h17_44 (ChainAt.cons partS690k17h17_45 (ChainAt.cons partS690k17h17_46 (ChainAt.cons partS690k17h17_47 (ChainAt.cons partS690k17h17_48 (ChainAt.cons partS690k17h17_49 (ChainAt.cons partS690k17h17_50 (chainS690k17h17_51)))))))))))

private theorem coverS690k17h17 : Covers true policyS690k17h17 17 17 :=
  ChainAt.cons partS690k17h17_0 (ChainAt.cons partS690k17h17_1 (ChainAt.cons partS690k17h17_2 (ChainAt.cons partS690k17h17_3 (ChainAt.cons partS690k17h17_4 (ChainAt.cons partS690k17h17_5 (ChainAt.cons partS690k17h17_6 (ChainAt.cons partS690k17h17_7 (ChainAt.cons partS690k17h17_8 (ChainAt.cons partS690k17h17_9 (ChainAt.cons partS690k17h17_10 (ChainAt.cons partS690k17h17_11 (ChainAt.cons partS690k17h17_12 (chainS690k17h17_13)))))))))))))

theorem rangeS690k17h17 : Section true 690 714 17 17 :=
  section_of (p:=9222) (u:=99417) (P:=43520) coverS690k17h17 tollS690k17h17 gainS690k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
