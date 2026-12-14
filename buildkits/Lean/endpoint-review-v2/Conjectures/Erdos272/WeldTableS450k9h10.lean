module

public import Conjectures.Erdos272.WeldChain

/-! Refined column bounds for boards 450 to 499, witness sizes 9 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.WeldCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k9h10 : Mid.Policy := ⟨450, 499, 18, 9, 10341, 92596, false⟩

private theorem gainS450k9h10 : WorstPoint.Gram.checkGain true 9 18367 450 50 = true := by
  decide +kernel

private theorem tollS450k9h10 : WorstPoint.crestToll policyS450k9h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k9h10_0 : entry true policyS450k9h10 9 10 254000 131849 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS450k9h10_3 : entry true policyS450k9h10 9 10 131849 123016 2 1457443 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_4 : entry true policyS450k9h10 9 10 123016 111734 2 1407947 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_5 : entry true policyS450k9h10 9 10 111734 99072 2 1342067 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_6 : entry true policyS450k9h10 9 10 99072 88215 2 1264031 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_7 : entry true policyS450k9h10 9 10 88215 80218 2 1193043 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_8 : entry true policyS450k9h10 9 10 80218 75491 2 1137913 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_9 : entry true policyS450k9h10 9 10 75491 72720 2 1104027 0 78134 = true := by
  decide +kernel

private theorem partS450k9h10_11 : entry true policyS450k9h10 9 10 72720 67890 2 1083667 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_12 : entry true policyS450k9h10 9 10 67890 63410 3 1047231 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_13 : entry true policyS450k9h10 9 10 63410 58416 3 1012255 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_14 : entry true policyS450k9h10 9 10 58416 53513 3 971779 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_15 : entry true policyS450k9h10 9 10 53513 48196 3 930317 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_16 : entry true policyS450k9h10 9 10 48196 43207 3 883145 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_17 : entry true policyS450k9h10 9 10 43207 38360 3 836453 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_18 : entry true policyS450k9h10 9 10 38360 33790 3 788431 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_19 : entry true policyS450k9h10 9 10 33790 29586 3 740285 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_20 : entry true policyS450k9h10 9 10 29586 26082 3 693025 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_21 : entry true policyS450k9h10 9 10 26082 23212 3 650999 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_22 : entry true policyS450k9h10 9 10 23212 20824 3 614421 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_23 : entry true policyS450k9h10 9 10 20824 18862 3 582223 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_24 : entry true policyS450k9h10 9 10 18862 17336 3 554357 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_25 : entry true policyS450k9h10 9 10 17336 15778 3 531667 0 39067 = true := by
  decide +kernel

private theorem partS450k9h10_27 : entry true policyS450k9h10 9 10 15778 12748 3 507445 0 16035 = true := by
  decide +kernel

private theorem partS450k9h10_28 : entry true policyS450k9h10 9 10 12748 10688 3 456631 0 16035 = true := by
  decide +kernel

private theorem partS450k9h10_30 : entry true policyS450k9h10 9 10 10688 8553 3 418533 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_31 : entry true policyS450k9h10 9 10 8553 7078 3 374931 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_32 : entry true policyS450k9h10 9 10 7078 6101 3 341525 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_33 : entry true policyS450k9h10 9 10 6101 5437 3 317437 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_34 : entry true policyS450k9h10 9 10 5437 4966 3 299947 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_35 : entry true policyS450k9h10 9 10 4966 4648 3 286881 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_36 : entry true policyS450k9h10 9 10 4648 4361 3 277707 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_37 : entry true policyS450k9h10 9 10 4361 4178 3 269153 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_38 : entry true policyS450k9h10 9 10 4178 4054 3 263551 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_39 : entry true policyS450k9h10 9 10 4054 3983 3 259687 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_40 : entry true policyS450k9h10 9 10 3983 3925 3 257447 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_41 : entry true policyS450k9h10 9 10 3925 3869 3 255601 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_42 : entry true policyS450k9h10 9 10 3869 3823 3 253807 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_43 : entry true policyS450k9h10 9 10 3823 3787 3 252323 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_44 : entry true policyS450k9h10 9 10 3787 3641 2 251156 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_45 : entry true policyS450k9h10 9 10 3641 2485 2 246364 0 8017 = true := by
  decide +kernel

private theorem partS450k9h10_46 : entry true policyS450k9h10 9 10 2485 0 2 204400 0 8017 = true := by
  decide +kernel

private theorem chainS450k9h10_41 : ChainAt true policyS450k9h10 9 10 3925 0 8017 :=
  ChainAt.cons partS450k9h10_41 (ChainAt.cons partS450k9h10_42 (ChainAt.cons partS450k9h10_43 (ChainAt.cons partS450k9h10_44 (ChainAt.cons partS450k9h10_45 (ChainAt.endAt partS450k9h10_46)))))

private theorem partS450k9h10_47 : entry true policyS450k9h10 9 10 10688 8009 3 348341 8017 16035 = true := by
  decide +kernel

private theorem partS450k9h10_48 : entry true policyS450k9h10 9 10 8009 6035 3 274541 8017 16035 = true := by
  decide +kernel

private theorem partS450k9h10_49 : entry true policyS450k9h10 9 10 6035 3998 3 201815 8017 16035 = true := by
  decide +kernel

private theorem partS450k9h10_50 : entry true policyS450k9h10 9 10 3998 0 2 1159309189782 8017 16035 = true := by
  decide +kernel

private theorem chainS450k9h10_29 : ChainAt true policyS450k9h10 9 10 10688 0 16035 :=
  ChainAt.split (mid:=8017) (ChainAt.cons partS450k9h10_30 (ChainAt.cons partS450k9h10_31 (ChainAt.cons partS450k9h10_32 (ChainAt.cons partS450k9h10_33 (ChainAt.cons partS450k9h10_34 (ChainAt.cons partS450k9h10_35 (ChainAt.cons partS450k9h10_36 (ChainAt.cons partS450k9h10_37 (ChainAt.cons partS450k9h10_38 (ChainAt.cons partS450k9h10_39 (ChainAt.cons partS450k9h10_40 (chainS450k9h10_41)))))))))))) (ChainAt.cons partS450k9h10_47 (ChainAt.cons partS450k9h10_48 (ChainAt.cons partS450k9h10_49 (ChainAt.endAt partS450k9h10_50))))

private theorem chainS450k9h10_27 : ChainAt true policyS450k9h10 9 10 15778 0 16035 :=
  ChainAt.cons partS450k9h10_27 (ChainAt.cons partS450k9h10_28 (chainS450k9h10_29))

private theorem partS450k9h10_51 : entry true policyS450k9h10 9 10 15778 10375 3 390903 16035 39067 = true := by
  decide +kernel

private theorem partS450k9h10_52 : entry true policyS450k9h10 9 10 10375 4901 3 233919 16035 39067 = true := by
  decide +kernel

private theorem chainS450k9h10_53 : ChainAt true policyS450k9h10 9 10 4901 16035 39067 :=
  ChainAt.close (by decide +kernel : min 39067 (Maple.exteriorCost 4901) < 16035)

private theorem chainS450k9h10_51 : ChainAt true policyS450k9h10 9 10 15778 16035 39067 :=
  ChainAt.cons partS450k9h10_51 (ChainAt.cons partS450k9h10_52 (chainS450k9h10_53))

private theorem chainS450k9h10_26 : ChainAt true policyS450k9h10 9 10 15778 0 39067 :=
  ChainAt.split (mid:=16035) (chainS450k9h10_27) (chainS450k9h10_51)

private theorem chainS450k9h10_13 : ChainAt true policyS450k9h10 9 10 63410 0 39067 :=
  ChainAt.cons partS450k9h10_13 (ChainAt.cons partS450k9h10_14 (ChainAt.cons partS450k9h10_15 (ChainAt.cons partS450k9h10_16 (ChainAt.cons partS450k9h10_17 (ChainAt.cons partS450k9h10_18 (ChainAt.cons partS450k9h10_19 (ChainAt.cons partS450k9h10_20 (ChainAt.cons partS450k9h10_21 (ChainAt.cons partS450k9h10_22 (ChainAt.cons partS450k9h10_23 (ChainAt.cons partS450k9h10_24 (ChainAt.cons partS450k9h10_25 (chainS450k9h10_26)))))))))))))

private theorem partS450k9h10_54 : entry true policyS450k9h10 9 10 72720 65617 3 1008927 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_55 : entry true policyS450k9h10 9 10 65617 57718 3 945367 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_56 : entry true policyS450k9h10 9 10 57718 49157 3 868665 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_57 : entry true policyS450k9h10 9 10 49157 41029 3 776015 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_58 : entry true policyS450k9h10 9 10 41029 33455 3 674771 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_59 : entry true policyS450k9h10 9 10 33455 25242 3 561517 39067 78134 = true := by
  decide +kernel

private theorem partS450k9h10_60 : entry true policyS450k9h10 9 10 25242 14692 3 395291 39067 78134 = true := by
  decide +kernel

private theorem chainS450k9h10_61 : ChainAt true policyS450k9h10 9 10 14692 39067 78134 :=
  ChainAt.close (by decide +kernel : min 78134 (Maple.exteriorCost 14692) < 39067)

private theorem chainS450k9h10_56 : ChainAt true policyS450k9h10 9 10 57718 39067 78134 :=
  ChainAt.cons partS450k9h10_56 (ChainAt.cons partS450k9h10_57 (ChainAt.cons partS450k9h10_58 (ChainAt.cons partS450k9h10_59 (ChainAt.cons partS450k9h10_60 (chainS450k9h10_61)))))

private theorem chainS450k9h10_10 : ChainAt true policyS450k9h10 9 10 72720 0 78134 :=
  ChainAt.split (mid:=39067) (ChainAt.cons partS450k9h10_11 (ChainAt.cons partS450k9h10_12 (chainS450k9h10_13))) (ChainAt.cons partS450k9h10_54 (ChainAt.cons partS450k9h10_55 (chainS450k9h10_56)))

private theorem partS450k9h10_62 : entry true policyS450k9h10 9 10 131849 115494 2 1389655 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_63 : entry true policyS450k9h10 9 10 115494 101611 2 1278075 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_64 : entry true policyS450k9h10 9 10 101611 89803 2 1173753 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_65 : entry true policyS450k9h10 9 10 89803 82125 2 1075707 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_66 : entry true policyS450k9h10 9 10 82125 77082 2 1005869 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_67 : entry true policyS450k9h10 9 10 77082 73641 3 956669 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_68 : entry true policyS450k9h10 9 10 73641 69562 3 921273 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_69 : entry true policyS450k9h10 9 10 69562 64098 3 877049 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_70 : entry true policyS450k9h10 9 10 64098 56469 3 813125 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_71 : entry true policyS450k9h10 9 10 56469 45685 3 711589 78134 156269 = true := by
  decide +kernel

private theorem partS450k9h10_72 : entry true policyS450k9h10 9 10 45685 30582 3 522251 78134 156269 = true := by
  decide +kernel

private theorem chainS450k9h10_73 : ChainAt true policyS450k9h10 9 10 30582 78134 156269 :=
  ChainAt.close (by decide +kernel : min 156269 (Maple.exteriorCost 30582) < 78134)

private theorem chainS450k9h10_72 : ChainAt true policyS450k9h10 9 10 45685 78134 156269 :=
  ChainAt.cons partS450k9h10_72 (chainS450k9h10_73)

private theorem chainS450k9h10_2 : ChainAt true policyS450k9h10 9 10 131849 0 156269 :=
  ChainAt.split (mid:=78134) (ChainAt.cons partS450k9h10_3 (ChainAt.cons partS450k9h10_4 (ChainAt.cons partS450k9h10_5 (ChainAt.cons partS450k9h10_6 (ChainAt.cons partS450k9h10_7 (ChainAt.cons partS450k9h10_8 (ChainAt.cons partS450k9h10_9 (chainS450k9h10_10)))))))) (ChainAt.cons partS450k9h10_62 (ChainAt.cons partS450k9h10_63 (ChainAt.cons partS450k9h10_64 (ChainAt.cons partS450k9h10_65 (ChainAt.cons partS450k9h10_66 (ChainAt.cons partS450k9h10_67 (ChainAt.cons partS450k9h10_68 (ChainAt.cons partS450k9h10_69 (ChainAt.cons partS450k9h10_70 (ChainAt.cons partS450k9h10_71 (chainS450k9h10_72)))))))))))

private theorem partS450k9h10_74 : entry true policyS450k9h10 9 10 131849 119342 2 1295861 156269 1000000 = true := by
  decide +kernel

private theorem partS450k9h10_75 : entry true policyS450k9h10 9 10 119342 105929 2 1187597 156269 1000000 = true := by
  decide +kernel

private theorem partS450k9h10_76 : entry true policyS450k9h10 9 10 105929 92402 2 1054013 156269 1000000 = true := by
  decide +kernel

private theorem partS450k9h10_77 : entry true policyS450k9h10 9 10 92402 79542 2 888469 156269 1000000 = true := by
  decide +kernel

private theorem partS450k9h10_78 : entry true policyS450k9h10 9 10 79542 56923 3 664239 156269 1000000 = true := by
  decide +kernel

private theorem chainS450k9h10_79 : ChainAt true policyS450k9h10 9 10 56923 156269 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 56923) < 156269)

private theorem chainS450k9h10_1 : ChainAt true policyS450k9h10 9 10 131849 0 1000000 :=
  ChainAt.split (mid:=156269) (chainS450k9h10_2) (ChainAt.cons partS450k9h10_74 (ChainAt.cons partS450k9h10_75 (ChainAt.cons partS450k9h10_76 (ChainAt.cons partS450k9h10_77 (ChainAt.cons partS450k9h10_78 (chainS450k9h10_79))))))

private theorem coverS450k9h10 : Covers true policyS450k9h10 9 10 :=
  ChainAt.cons partS450k9h10_0 (chainS450k9h10_1)

theorem rangeS450k9h10 : Section true 450 499 9 10 :=
  section_of (N:=450) (M:=499) (k:=9) (H:=10) (p:=10341) (u:=92596) (P:=18367) coverS450k9h10 tollS450k9h10 gainS450k9h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.WeldCheck
