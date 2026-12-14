module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k18h18 : Mid.Policy := ⟨632, 660, 8, 5, 10580, 101402, false⟩

private theorem gainS632k18h18 : WorstPoint.Gram.checkGain true 18 45862 632 29 = true := by
  decide +kernel

private theorem tollS632k18h18 : WorstPoint.hitToll policyS632k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k18h18_0 : entry true policyS632k18h18 18 18 254000 157626 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_1 : entry true policyS632k18h18 18 18 157626 140194 4 1591287 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_2 : entry true policyS632k18h18 18 18 140194 131820 4 1500901 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_3 : entry true policyS632k18h18 18 18 131820 127840 4 1455483 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_4 : entry true policyS632k18h18 18 18 127840 125939 5 1433391 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_5 : entry true policyS632k18h18 18 18 125939 124754 5 1422717 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_6 : entry true policyS632k18h18 18 18 124754 119716 5 1416023 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_7 : entry true policyS632k18h18 18 18 119716 114800 5 1387203 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_8 : entry true policyS632k18h18 18 18 114800 110365 5 1358487 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_9 : entry true policyS632k18h18 18 18 110365 107055 5 1332051 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_10 : entry true policyS632k18h18 18 18 107055 104548 5 1311973 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_11 : entry true policyS632k18h18 18 18 104548 102800 5 1296557 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_12 : entry true policyS632k18h18 18 18 102800 101522 5 1285699 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_13 : entry true policyS632k18h18 18 18 101522 100619 5 1277703 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_14 : entry true policyS632k18h18 18 18 100619 99974 5 1272021 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_15 : entry true policyS632k18h18 18 18 99974 99535 5 1267949 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_16 : entry true policyS632k18h18 18 18 99535 99256 5 1265169 0 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_18 : entry true policyS632k18h18 18 18 99256 93050 5 1263399 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_19 : entry true policyS632k18h18 18 18 93050 89348 5 1223365 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_20 : entry true policyS632k18h18 18 18 89348 87321 5 1198847 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_21 : entry true policyS632k18h18 18 18 87321 85997 5 1185207 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_22 : entry true policyS632k18h18 18 18 85997 85131 5 1176211 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_23 : entry true policyS632k18h18 18 18 85131 84668 5 1170291 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_24 : entry true policyS632k18h18 18 18 84668 84415 5 1167113 0 111743 = true := by
  decide +kernel

private theorem partS632k18h18_26 : entry true policyS632k18h18 18 18 84415 81101 5 1165373 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_27 : entry true policyS632k18h18 18 18 81101 79223 5 1142331 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_28 : entry true policyS632k18h18 18 18 79223 78059 5 1129065 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_29 : entry true policyS632k18h18 18 18 78059 77466 5 1120763 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_30 : entry true policyS632k18h18 18 18 77466 76604 5 1116510 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_31 : entry true policyS632k18h18 18 18 76604 75359 5 1110298 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_32 : entry true policyS632k18h18 18 18 75359 73579 5 1101264 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_33 : entry true policyS632k18h18 18 18 73579 70983 5 1088218 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_34 : entry true policyS632k18h18 18 18 70983 67030 5 1068906 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_35 : entry true policyS632k18h18 18 18 67030 61194 5 1038808 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_36 : entry true policyS632k18h18 18 18 61194 52522 4 992698 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_37 : entry true policyS632k18h18 18 18 52522 39069 4 919908 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_38 : entry true policyS632k18h18 18 18 39069 17692 4 793836 0 55871 = true := by
  decide +kernel

private theorem partS632k18h18_39 : entry true policyS632k18h18 18 18 17692 0 2 535246 0 55871 = true := by
  decide +kernel

private theorem chainS632k18h18_27 : ChainAt true policyS632k18h18 18 18 81101 0 55871 :=
  ChainAt.cons partS632k18h18_27 (ChainAt.cons partS632k18h18_28 (ChainAt.cons partS632k18h18_29 (ChainAt.cons partS632k18h18_30 (ChainAt.cons partS632k18h18_31 (ChainAt.cons partS632k18h18_32 (ChainAt.cons partS632k18h18_33 (ChainAt.cons partS632k18h18_34 (ChainAt.cons partS632k18h18_35 (ChainAt.cons partS632k18h18_36 (ChainAt.cons partS632k18h18_37 (ChainAt.cons partS632k18h18_38 (ChainAt.endAt partS632k18h18_39))))))))))))

private theorem partS632k18h18_40 : entry true policyS632k18h18 18 18 84415 81755 5 1072105 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_41 : entry true policyS632k18h18 18 18 81755 80074 5 1049609 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_42 : entry true policyS632k18h18 18 18 80074 78839 5 1035109 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_43 : entry true policyS632k18h18 18 18 78839 78128 5 1024307 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_44 : entry true policyS632k18h18 18 18 78128 77718 5 1018031 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_45 : entry true policyS632k18h18 18 18 77718 77467 5 1014391 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_46 : entry true policyS632k18h18 18 18 77467 77242 5 1012157 55871 111743 = true := by
  decide +kernel

private theorem partS632k18h18_48 : entry true policyS632k18h18 18 18 77242 75459 5 1010149 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_49 : entry true policyS632k18h18 18 18 75459 73416 5 994068 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_50 : entry true policyS632k18h18 18 18 73416 70394 5 975276 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_51 : entry true policyS632k18h18 18 18 70394 65859 5 946702 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_52 : entry true policyS632k18h18 18 18 65859 59060 5 901876 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_53 : entry true policyS632k18h18 18 18 59060 48792 5 829420 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_54 : entry true policyS632k18h18 18 18 48792 32683 5 703322 55871 83807 = true := by
  decide +kernel

private theorem partS632k18h18_55 : entry true policyS632k18h18 18 18 32683 3204 5 412342 55871 83807 = true := by
  decide +kernel

private theorem chainS632k18h18_56 : ChainAt true policyS632k18h18 18 18 3204 55871 83807 :=
  ChainAt.close (by decide +kernel : min 83807 (Maple.exteriorCost 3204) < 55871)

private theorem chainS632k18h18_55 : ChainAt true policyS632k18h18 18 18 32683 55871 83807 :=
  ChainAt.cons partS632k18h18_55 (chainS632k18h18_56)

private theorem partS632k18h18_57 : entry true policyS632k18h18 18 18 77242 74947 5 941213 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_58 : entry true policyS632k18h18 18 18 74947 73047 5 916998 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_59 : entry true policyS632k18h18 18 18 73047 70271 5 896342 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_60 : entry true policyS632k18h18 18 18 70271 66062 5 865058 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_61 : entry true policyS632k18h18 18 18 66062 59593 5 814734 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_62 : entry true policyS632k18h18 18 18 59593 49555 5 728602 83807 111743 = true := by
  decide +kernel

private theorem partS632k18h18_63 : entry true policyS632k18h18 18 18 49555 32016 5 558782 83807 111743 = true := by
  decide +kernel

private theorem chainS632k18h18_64 : ChainAt true policyS632k18h18 18 18 32016 83807 111743 :=
  ChainAt.close (by decide +kernel : min 111743 (Maple.exteriorCost 32016) < 83807)

private theorem chainS632k18h18_47 : ChainAt true policyS632k18h18 18 18 77242 55871 111743 :=
  ChainAt.split (mid:=83807) (ChainAt.cons partS632k18h18_48 (ChainAt.cons partS632k18h18_49 (ChainAt.cons partS632k18h18_50 (ChainAt.cons partS632k18h18_51 (ChainAt.cons partS632k18h18_52 (ChainAt.cons partS632k18h18_53 (ChainAt.cons partS632k18h18_54 (chainS632k18h18_55)))))))) (ChainAt.cons partS632k18h18_57 (ChainAt.cons partS632k18h18_58 (ChainAt.cons partS632k18h18_59 (ChainAt.cons partS632k18h18_60 (ChainAt.cons partS632k18h18_61 (ChainAt.cons partS632k18h18_62 (ChainAt.cons partS632k18h18_63 (chainS632k18h18_64))))))))

private theorem chainS632k18h18_41 : ChainAt true policyS632k18h18 18 18 81755 55871 111743 :=
  ChainAt.cons partS632k18h18_41 (ChainAt.cons partS632k18h18_42 (ChainAt.cons partS632k18h18_43 (ChainAt.cons partS632k18h18_44 (ChainAt.cons partS632k18h18_45 (ChainAt.cons partS632k18h18_46 (chainS632k18h18_47))))))

private theorem chainS632k18h18_25 : ChainAt true policyS632k18h18 18 18 84415 0 111743 :=
  ChainAt.split (mid:=55871) (ChainAt.cons partS632k18h18_26 (chainS632k18h18_27)) (ChainAt.cons partS632k18h18_40 (chainS632k18h18_41))

private theorem partS632k18h18_65 : entry true policyS632k18h18 18 18 99256 94038 5 1089299 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_66 : entry true policyS632k18h18 18 18 94038 89683 5 1039467 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_67 : entry true policyS632k18h18 18 18 89683 86189 5 995407 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_68 : entry true policyS632k18h18 18 18 86189 83107 5 958143 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_69 : entry true policyS632k18h18 18 18 83107 80592 5 923619 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_70 : entry true policyS632k18h18 18 18 80592 78160 5 894127 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_71 : entry true policyS632k18h18 18 18 78160 76111 5 864311 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_72 : entry true policyS632k18h18 18 18 76111 74225 5 838061 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_73 : entry true policyS632k18h18 18 18 74225 72506 5 812863 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_74 : entry true policyS632k18h18 18 18 72506 70385 5 788912 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_75 : entry true policyS632k18h18 18 18 70385 66727 5 757876 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_76 : entry true policyS632k18h18 18 18 66727 59985 5 699586 111743 1000000 = true := by
  decide +kernel

private theorem partS632k18h18_77 : entry true policyS632k18h18 18 18 59985 46937 5 566926 111743 1000000 = true := by
  decide +kernel

private theorem chainS632k18h18_78 : ChainAt true policyS632k18h18 18 18 46937 111743 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46937) < 111743)

private theorem chainS632k18h18_74 : ChainAt true policyS632k18h18 18 18 72506 111743 1000000 :=
  ChainAt.cons partS632k18h18_74 (ChainAt.cons partS632k18h18_75 (ChainAt.cons partS632k18h18_76 (ChainAt.cons partS632k18h18_77 (chainS632k18h18_78))))

private theorem chainS632k18h18_17 : ChainAt true policyS632k18h18 18 18 99256 0 1000000 :=
  ChainAt.split (mid:=111743) (ChainAt.cons partS632k18h18_18 (ChainAt.cons partS632k18h18_19 (ChainAt.cons partS632k18h18_20 (ChainAt.cons partS632k18h18_21 (ChainAt.cons partS632k18h18_22 (ChainAt.cons partS632k18h18_23 (ChainAt.cons partS632k18h18_24 (chainS632k18h18_25)))))))) (ChainAt.cons partS632k18h18_65 (ChainAt.cons partS632k18h18_66 (ChainAt.cons partS632k18h18_67 (ChainAt.cons partS632k18h18_68 (ChainAt.cons partS632k18h18_69 (ChainAt.cons partS632k18h18_70 (ChainAt.cons partS632k18h18_71 (ChainAt.cons partS632k18h18_72 (ChainAt.cons partS632k18h18_73 (chainS632k18h18_74))))))))))

private theorem chainS632k18h18_13 : ChainAt true policyS632k18h18 18 18 101522 0 1000000 :=
  ChainAt.cons partS632k18h18_13 (ChainAt.cons partS632k18h18_14 (ChainAt.cons partS632k18h18_15 (ChainAt.cons partS632k18h18_16 (chainS632k18h18_17))))

private theorem coverS632k18h18 : Covers true policyS632k18h18 18 18 :=
  ChainAt.cons partS632k18h18_0 (ChainAt.cons partS632k18h18_1 (ChainAt.cons partS632k18h18_2 (ChainAt.cons partS632k18h18_3 (ChainAt.cons partS632k18h18_4 (ChainAt.cons partS632k18h18_5 (ChainAt.cons partS632k18h18_6 (ChainAt.cons partS632k18h18_7 (ChainAt.cons partS632k18h18_8 (ChainAt.cons partS632k18h18_9 (ChainAt.cons partS632k18h18_10 (ChainAt.cons partS632k18h18_11 (ChainAt.cons partS632k18h18_12 (chainS632k18h18_13)))))))))))))

theorem rangeS632k18h18 : Section true 632 660 18 18 :=
  section_of (p:=10580) (u:=101402) (P:=45862) coverS632k18h18 tollS632k18h18 gainS632k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
