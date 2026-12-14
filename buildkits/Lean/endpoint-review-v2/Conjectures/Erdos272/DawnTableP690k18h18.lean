module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 690 to 696, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP690k18h18 : Mid.Policy := ⟨690, 696, 8, 5, 9127, 98070, false⟩

private theorem gainP690k18h18 : WorstPoint.Gram.checkGain false 18 38803 690 7 = true := by
  decide +kernel

private theorem tollP690k18h18 : WorstPoint.hitToll policyP690k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP690k18h18_0 : entry false policyP690k18h18 18 18 254000 143769 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_1 : entry false policyP690k18h18 18 18 143769 117803 4 1519877 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_2 : entry false policyP690k18h18 18 18 117803 99681 4 1376099 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_3 : entry false policyP690k18h18 18 18 99681 88239 4 1266093 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_4 : entry false policyP690k18h18 18 18 88239 81520 4 1191405 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_5 : entry false policyP690k18h18 18 18 81520 77240 4 1145271 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_6 : entry false policyP690k18h18 18 18 77240 74924 4 1114885 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_7 : entry false policyP690k18h18 18 18 74924 73501 4 1098091 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_8 : entry false policyP690k18h18 18 18 73501 72426 4 1087645 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_9 : entry false policyP690k18h18 18 18 72426 71766 4 1079685 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_10 : entry false policyP690k18h18 18 18 71766 71345 4 1074769 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_11 : entry false policyP690k18h18 18 18 71345 71048 4 1071621 0 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_13 : entry false policyP690k18h18 18 18 71048 66929 5 1069395 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_14 : entry false policyP690k18h18 18 18 66929 64653 5 1038027 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_15 : entry false policyP690k18h18 18 18 64653 62934 5 1020281 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_16 : entry false policyP690k18h18 18 18 62934 61967 5 1006667 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_17 : entry false policyP690k18h18 18 18 61967 61395 5 998929 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_18 : entry false policyP690k18h18 18 18 61395 61058 5 994323 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_19 : entry false policyP690k18h18 18 18 61058 60798 5 991599 0 76973 = true := by
  decide +kernel

private theorem partP690k18h18_21 : entry false policyP690k18h18 18 18 60798 58415 5 989493 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_22 : entry false policyP690k18h18 18 18 58415 56791 5 969969 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_23 : entry false policyP690k18h18 18 18 56791 55781 5 956437 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_24 : entry false policyP690k18h18 18 18 55781 55157 5 947923 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_25 : entry false policyP690k18h18 18 18 55157 54186 4 942622 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_26 : entry false policyP690k18h18 18 18 54186 52378 4 934316 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_27 : entry false policyP690k18h18 18 18 52378 49116 4 918650 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_28 : entry false policyP690k18h18 18 18 49116 43152 4 889686 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_29 : entry false policyP690k18h18 18 18 43152 31971 4 834124 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_30 : entry false policyP690k18h18 18 18 31971 10531 4 718418 0 38486 = true := by
  decide +kernel

private theorem partP690k18h18_31 : entry false policyP690k18h18 18 18 10531 0 2 413684 0 38486 = true := by
  decide +kernel

private theorem chainP690k18h18_27 : ChainAt false policyP690k18h18 18 18 52378 0 38486 :=
  ChainAt.cons partP690k18h18_27 (ChainAt.cons partP690k18h18_28 (ChainAt.cons partP690k18h18_29 (ChainAt.cons partP690k18h18_30 (ChainAt.endAt partP690k18h18_31))))

private theorem partP690k18h18_32 : entry false policyP690k18h18 18 18 60798 59924 5 989493 38486 76973 = true := by
  decide +kernel

private theorem partP690k18h18_33 : entry false policyP690k18h18 18 18 59924 59330 5 982377 38486 76973 = true := by
  decide +kernel

private theorem partP690k18h18_34 : entry false policyP690k18h18 18 18 59330 58990 5 977513 38486 76973 = true := by
  decide +kernel

private theorem partP690k18h18_35 : entry false policyP690k18h18 18 18 58990 58560 5 974717 38486 76973 = true := by
  decide +kernel

private theorem partP690k18h18_36 : entry false policyP690k18h18 18 18 58560 58301 5 971169 38486 76973 = true := by
  decide +kernel

private theorem partP690k18h18_38 : entry false policyP690k18h18 18 18 58301 56881 5 969027 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_39 : entry false policyP690k18h18 18 18 56881 55902 5 957191 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_40 : entry false policyP690k18h18 18 18 55902 54911 4 948946 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_41 : entry false policyP690k18h18 18 18 54911 53075 4 940524 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_42 : entry false policyP690k18h18 18 18 53075 49824 4 924722 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_43 : entry false policyP690k18h18 18 18 49824 43965 4 896052 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_44 : entry false policyP690k18h18 18 18 43965 33123 4 841914 38486 57729 = true := by
  decide +kernel

private theorem partP690k18h18_45 : entry false policyP690k18h18 18 18 33123 12477 4 731190 38486 57729 = true := by
  decide +kernel

private theorem chainP690k18h18_46 : ChainAt false policyP690k18h18 18 18 12477 38486 57729 :=
  ChainAt.close (by decide +kernel : min 57729 (Maple.exteriorCost 12477) < 38486)

private theorem chainP690k18h18_38 : ChainAt false policyP690k18h18 18 18 58301 38486 57729 :=
  ChainAt.cons partP690k18h18_38 (ChainAt.cons partP690k18h18_39 (ChainAt.cons partP690k18h18_40 (ChainAt.cons partP690k18h18_41 (ChainAt.cons partP690k18h18_42 (ChainAt.cons partP690k18h18_43 (ChainAt.cons partP690k18h18_44 (ChainAt.cons partP690k18h18_45 (chainP690k18h18_46))))))))

private theorem partP690k18h18_47 : entry false policyP690k18h18 18 18 58301 57245 5 969027 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_48 : entry false policyP690k18h18 18 18 57245 56477 5 960239 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_49 : entry false policyP690k18h18 18 18 56477 55898 4 953796 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_50 : entry false policyP690k18h18 18 18 55898 54870 4 948912 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_51 : entry false policyP690k18h18 18 18 54870 52992 4 940174 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_52 : entry false policyP690k18h18 18 18 52992 49646 4 924000 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_53 : entry false policyP690k18h18 18 18 49646 43545 4 894456 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_54 : entry false policyP690k18h18 18 18 43545 32229 4 837898 57729 76973 = true := by
  decide +kernel

private theorem partP690k18h18_55 : entry false policyP690k18h18 18 18 32229 9335 4 721298 57729 76973 = true := by
  decide +kernel

private theorem chainP690k18h18_56 : ChainAt false policyP690k18h18 18 18 9335 57729 76973 :=
  ChainAt.close (by decide +kernel : min 76973 (Maple.exteriorCost 9335) < 57729)

private theorem chainP690k18h18_47 : ChainAt false policyP690k18h18 18 18 58301 57729 76973 :=
  ChainAt.cons partP690k18h18_47 (ChainAt.cons partP690k18h18_48 (ChainAt.cons partP690k18h18_49 (ChainAt.cons partP690k18h18_50 (ChainAt.cons partP690k18h18_51 (ChainAt.cons partP690k18h18_52 (ChainAt.cons partP690k18h18_53 (ChainAt.cons partP690k18h18_54 (ChainAt.cons partP690k18h18_55 (chainP690k18h18_56)))))))))

private theorem chainP690k18h18_37 : ChainAt false policyP690k18h18 18 18 58301 38486 76973 :=
  ChainAt.split (mid:=57729) (chainP690k18h18_38) (chainP690k18h18_47)

private theorem chainP690k18h18_20 : ChainAt false policyP690k18h18 18 18 60798 0 76973 :=
  ChainAt.split (mid:=38486) (ChainAt.cons partP690k18h18_21 (ChainAt.cons partP690k18h18_22 (ChainAt.cons partP690k18h18_23 (ChainAt.cons partP690k18h18_24 (ChainAt.cons partP690k18h18_25 (ChainAt.cons partP690k18h18_26 (chainP690k18h18_27))))))) (ChainAt.cons partP690k18h18_32 (ChainAt.cons partP690k18h18_33 (ChainAt.cons partP690k18h18_34 (ChainAt.cons partP690k18h18_35 (ChainAt.cons partP690k18h18_36 (chainP690k18h18_37))))))

private theorem chainP690k18h18_13 : ChainAt false policyP690k18h18 18 18 71048 0 76973 :=
  ChainAt.cons partP690k18h18_13 (ChainAt.cons partP690k18h18_14 (ChainAt.cons partP690k18h18_15 (ChainAt.cons partP690k18h18_16 (ChainAt.cons partP690k18h18_17 (ChainAt.cons partP690k18h18_18 (ChainAt.cons partP690k18h18_19 (chainP690k18h18_20)))))))

private theorem partP690k18h18_57 : entry false policyP690k18h18 18 18 71048 69739 5 1069395 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_58 : entry false policyP690k18h18 18 18 69739 68746 5 1059527 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_59 : entry false policyP690k18h18 18 18 68746 67925 5 1051981 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_60 : entry false policyP690k18h18 18 18 67925 67343 5 1045699 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_61 : entry false policyP690k18h18 18 18 67343 66925 5 1041223 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_62 : entry false policyP690k18h18 18 18 66925 66591 5 1037997 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_63 : entry false policyP690k18h18 18 18 66591 66343 5 1035411 76973 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_65 : entry false policyP690k18h18 18 18 66343 64294 5 1033487 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_66 : entry false policyP690k18h18 18 18 64294 62652 5 1017453 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_67 : entry false policyP690k18h18 18 18 62652 61556 5 1004417 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_68 : entry false policyP690k18h18 18 18 61556 60800 5 995621 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_69 : entry false policyP690k18h18 18 18 60800 60226 5 989509 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_70 : entry false policyP690k18h18 18 18 60226 59820 5 984841 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_71 : entry false policyP690k18h18 18 18 59820 59505 5 981527 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_72 : entry false policyP690k18h18 18 18 59505 59285 5 978947 76973 109935 = true := by
  decide +kernel

private theorem partP690k18h18_74 : entry false policyP690k18h18 18 18 59285 57810 5 977143 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_75 : entry false policyP690k18h18 18 18 57810 56635 5 964951 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_76 : entry false policyP690k18h18 18 18 56635 55736 4 955126 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_77 : entry false policyP690k18h18 18 18 55736 54133 4 947540 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_78 : entry false policyP690k18h18 18 18 54133 51181 4 933860 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_79 : entry false policyP690k18h18 18 18 51181 45743 4 908130 76973 93454 = true := by
  decide +kernel

private theorem partP690k18h18_80 : entry false policyP690k18h18 18 18 45743 35618 4 858706 76973 93454 = true := by
  decide +kernel

private theorem chainP690k18h18_81 : ChainAt false policyP690k18h18 18 18 35618 76973 93454 :=
  ChainAt.close (by decide +kernel : min 93454 (Maple.exteriorCost 35618) < 76973)

private theorem partP690k18h18_82 : entry false policyP690k18h18 18 18 59285 57514 5 977143 93454 109935 = true := by
  decide +kernel

private theorem partP690k18h18_83 : entry false policyP690k18h18 18 18 57514 55889 5 962485 93454 109935 = true := by
  decide +kernel

private theorem partP690k18h18_84 : entry false policyP690k18h18 18 18 55889 53805 4 948836 93454 109935 = true := by
  decide +kernel

private theorem partP690k18h18_85 : entry false policyP690k18h18 18 18 53805 49857 4 931038 93454 109935 = true := by
  decide +kernel

private theorem partP690k18h18_86 : entry false policyP690k18h18 18 18 49857 42024 4 896348 93454 109935 = true := by
  decide +kernel

private theorem chainP690k18h18_87 : ChainAt false policyP690k18h18 18 18 42024 93454 109935 :=
  ChainAt.close (by decide +kernel : min 109935 (Maple.exteriorCost 42024) < 93454)

private theorem chainP690k18h18_73 : ChainAt false policyP690k18h18 18 18 59285 76973 109935 :=
  ChainAt.split (mid:=93454) (ChainAt.cons partP690k18h18_74 (ChainAt.cons partP690k18h18_75 (ChainAt.cons partP690k18h18_76 (ChainAt.cons partP690k18h18_77 (ChainAt.cons partP690k18h18_78 (ChainAt.cons partP690k18h18_79 (ChainAt.cons partP690k18h18_80 (chainP690k18h18_81)))))))) (ChainAt.cons partP690k18h18_82 (ChainAt.cons partP690k18h18_83 (ChainAt.cons partP690k18h18_84 (ChainAt.cons partP690k18h18_85 (ChainAt.cons partP690k18h18_86 (chainP690k18h18_87))))))

private theorem chainP690k18h18_71 : ChainAt false policyP690k18h18 18 18 59820 76973 109935 :=
  ChainAt.cons partP690k18h18_71 (ChainAt.cons partP690k18h18_72 (chainP690k18h18_73))

private theorem partP690k18h18_88 : entry false policyP690k18h18 18 18 66343 63935 5 1033487 109935 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_89 : entry false policyP690k18h18 18 18 63935 61169 5 1014617 109935 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_90 : entry false policyP690k18h18 18 18 61169 58526 5 992497 109935 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_91 : entry false policyP690k18h18 18 18 58526 55275 5 970887 109935 1000000 = true := by
  decide +kernel

private theorem partP690k18h18_92 : entry false policyP690k18h18 18 18 55275 50707 4 943626 109935 1000000 = true := by
  decide +kernel

private theorem chainP690k18h18_93 : ChainAt false policyP690k18h18 18 18 50707 109935 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 50707) < 109935)

private theorem chainP690k18h18_64 : ChainAt false policyP690k18h18 18 18 66343 76973 1000000 :=
  ChainAt.split (mid:=109935) (ChainAt.cons partP690k18h18_65 (ChainAt.cons partP690k18h18_66 (ChainAt.cons partP690k18h18_67 (ChainAt.cons partP690k18h18_68 (ChainAt.cons partP690k18h18_69 (ChainAt.cons partP690k18h18_70 (chainP690k18h18_71))))))) (ChainAt.cons partP690k18h18_88 (ChainAt.cons partP690k18h18_89 (ChainAt.cons partP690k18h18_90 (ChainAt.cons partP690k18h18_91 (ChainAt.cons partP690k18h18_92 (chainP690k18h18_93))))))

private theorem chainP690k18h18_57 : ChainAt false policyP690k18h18 18 18 71048 76973 1000000 :=
  ChainAt.cons partP690k18h18_57 (ChainAt.cons partP690k18h18_58 (ChainAt.cons partP690k18h18_59 (ChainAt.cons partP690k18h18_60 (ChainAt.cons partP690k18h18_61 (ChainAt.cons partP690k18h18_62 (ChainAt.cons partP690k18h18_63 (chainP690k18h18_64)))))))

private theorem chainP690k18h18_12 : ChainAt false policyP690k18h18 18 18 71048 0 1000000 :=
  ChainAt.split (mid:=76973) (chainP690k18h18_13) (chainP690k18h18_57)

private theorem coverP690k18h18 : Covers false policyP690k18h18 18 18 :=
  ChainAt.cons partP690k18h18_0 (ChainAt.cons partP690k18h18_1 (ChainAt.cons partP690k18h18_2 (ChainAt.cons partP690k18h18_3 (ChainAt.cons partP690k18h18_4 (ChainAt.cons partP690k18h18_5 (ChainAt.cons partP690k18h18_6 (ChainAt.cons partP690k18h18_7 (ChainAt.cons partP690k18h18_8 (ChainAt.cons partP690k18h18_9 (ChainAt.cons partP690k18h18_10 (ChainAt.cons partP690k18h18_11 (chainP690k18h18_12))))))))))))

theorem rangeP690k18h18 : Section false 690 696 18 18 :=
  section_of (p:=9127) (u:=98070) (P:=38803) coverP690k18h18 tollP690k18h18 gainP690k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
