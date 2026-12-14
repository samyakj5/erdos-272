module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 715 to 727, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP715k20h20 : Mid.Policy := ⟨715, 727, 8, 5, 9500, 98823, false⟩

private theorem gainP715k20h20 : WorstPoint.Gram.checkGain false 20 42490 715 13 = true := by
  decide +kernel

private theorem tollP715k20h20 : WorstPoint.hitToll policyP715k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP715k20h20_0 : entry false policyP715k20h20 20 20 254000 148726 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_1 : entry false policyP715k20h20 20 20 148726 126828 5 1545803 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_2 : entry false policyP715k20h20 20 20 126828 117491 5 1427719 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_3 : entry false policyP715k20h20 20 20 117491 105941 5 1374281 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_4 : entry false policyP715k20h20 20 20 105941 98530 5 1305145 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_5 : entry false policyP715k20h20 20 20 98530 94165 5 1258781 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_6 : entry false policyP715k20h20 20 20 94165 91664 5 1230655 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_7 : entry false policyP715k20h20 20 20 91664 89878 5 1214245 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_8 : entry false policyP715k20h20 20 20 89878 88956 5 1202389 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_9 : entry false policyP715k20h20 20 20 88956 88423 5 1196221 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_10 : entry false policyP715k20h20 20 20 88423 88096 5 1192643 0 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_12 : entry false policyP715k20h20 20 20 88096 83152 5 1190441 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_13 : entry false policyP715k20h20 20 20 83152 80674 5 1156645 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_14 : entry false policyP715k20h20 20 20 80674 79318 5 1139328 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_15 : entry false policyP715k20h20 20 20 79318 77588 5 1129740 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_16 : entry false policyP715k20h20 20 20 77588 75349 5 1117386 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_17 : entry false policyP715k20h20 20 20 75349 72065 5 1101192 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_18 : entry false policyP715k20h20 20 20 72065 67683 5 1076998 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_19 : entry false policyP715k20h20 20 20 67683 61837 5 1043840 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_20 : entry false policyP715k20h20 20 20 61837 53779 5 997882 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_21 : entry false policyP715k20h20 20 20 53779 42668 5 930812 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_22 : entry false policyP715k20h20 20 20 42668 25412 4 829450 0 97627 = true := by
  decide +kernel

private theorem partP715k20h20_23 : entry false policyP715k20h20 20 20 25412 0 3 640846 0 97627 = true := by
  decide +kernel

private theorem chainP715k20h20_13 : ChainAt false policyP715k20h20 20 20 83152 0 97627 :=
  ChainAt.cons partP715k20h20_13 (ChainAt.cons partP715k20h20_14 (ChainAt.cons partP715k20h20_15 (ChainAt.cons partP715k20h20_16 (ChainAt.cons partP715k20h20_17 (ChainAt.cons partP715k20h20_18 (ChainAt.cons partP715k20h20_19 (ChainAt.cons partP715k20h20_20 (ChainAt.cons partP715k20h20_21 (ChainAt.cons partP715k20h20_22 (ChainAt.endAt partP715k20h20_23))))))))))

private theorem partP715k20h20_24 : entry false policyP715k20h20 20 20 88096 86849 5 1190441 97627 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_25 : entry false policyP715k20h20 20 20 86849 85951 5 1182009 97627 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_26 : entry false policyP715k20h20 20 20 85951 85454 5 1175899 97627 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_27 : entry false policyP715k20h20 20 20 85454 85158 5 1172503 97627 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_29 : entry false policyP715k20h20 20 20 85158 82799 5 1170475 97627 142806 = true := by
  decide +kernel

private theorem partP715k20h20_30 : entry false policyP715k20h20 20 20 82799 81512 5 1154195 97627 142806 = true := by
  decide +kernel

private theorem partP715k20h20_31 : entry false policyP715k20h20 20 20 81512 80890 5 1145215 97627 142806 = true := by
  decide +kernel

private theorem partP715k20h20_32 : entry false policyP715k20h20 20 20 80890 80575 5 1140849 97627 142806 = true := by
  decide +kernel

private theorem partP715k20h20_34 : entry false policyP715k20h20 20 20 80575 79069 5 1138631 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_35 : entry false policyP715k20h20 20 20 79069 77392 5 1127970 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_36 : entry false policyP715k20h20 20 20 77392 75100 5 1115978 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_37 : entry false policyP715k20h20 20 20 75100 71772 5 1099376 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_38 : entry false policyP715k20h20 20 20 71772 67251 5 1074812 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_39 : entry false policyP715k20h20 20 20 67251 60978 5 1040512 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_40 : entry false policyP715k20h20 20 20 60978 51882 5 990950 97627 120216 = true := by
  decide +kernel

private theorem partP715k20h20_41 : entry false policyP715k20h20 20 20 51882 36385 5 914306 97627 120216 = true := by
  decide +kernel

private theorem chainP715k20h20_42 : ChainAt false policyP715k20h20 20 20 36385 97627 120216 :=
  ChainAt.close (by decide +kernel : min 120216 (Maple.exteriorCost 36385) < 97627)

private theorem chainP715k20h20_39 : ChainAt false policyP715k20h20 20 20 67251 97627 120216 :=
  ChainAt.cons partP715k20h20_39 (ChainAt.cons partP715k20h20_40 (ChainAt.cons partP715k20h20_41 (chainP715k20h20_42)))

private theorem partP715k20h20_43 : entry false policyP715k20h20 20 20 80575 79472 5 1138631 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_44 : entry false policyP715k20h20 20 20 79472 78905 5 1130833 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_45 : entry false policyP715k20h20 20 20 78905 78199 5 1126802 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_46 : entry false policyP715k20h20 20 20 78199 77161 5 1121764 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_47 : entry false policyP715k20h20 20 20 77161 75785 5 1114316 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_48 : entry false policyP715k20h20 20 20 75785 73925 5 1104364 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_49 : entry false policyP715k20h20 20 20 73925 70892 5 1090768 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_50 : entry false policyP715k20h20 20 20 70892 66673 5 1068224 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_51 : entry false policyP715k20h20 20 20 66673 60435 5 1036046 120216 142806 = true := by
  decide +kernel

private theorem partP715k20h20_52 : entry false policyP715k20h20 20 20 60435 49234 5 986542 120216 142806 = true := by
  decide +kernel

private theorem chainP715k20h20_53 : ChainAt false policyP715k20h20 20 20 49234 120216 142806 :=
  ChainAt.close (by decide +kernel : min 142806 (Maple.exteriorCost 49234) < 120216)

private theorem chainP715k20h20_48 : ChainAt false policyP715k20h20 20 20 75785 120216 142806 :=
  ChainAt.cons partP715k20h20_48 (ChainAt.cons partP715k20h20_49 (ChainAt.cons partP715k20h20_50 (ChainAt.cons partP715k20h20_51 (ChainAt.cons partP715k20h20_52 (chainP715k20h20_53)))))

private theorem chainP715k20h20_33 : ChainAt false policyP715k20h20 20 20 80575 97627 142806 :=
  ChainAt.split (mid:=120216) (ChainAt.cons partP715k20h20_34 (ChainAt.cons partP715k20h20_35 (ChainAt.cons partP715k20h20_36 (ChainAt.cons partP715k20h20_37 (ChainAt.cons partP715k20h20_38 (chainP715k20h20_39)))))) (ChainAt.cons partP715k20h20_43 (ChainAt.cons partP715k20h20_44 (ChainAt.cons partP715k20h20_45 (ChainAt.cons partP715k20h20_46 (ChainAt.cons partP715k20h20_47 (chainP715k20h20_48))))))

private theorem partP715k20h20_54 : entry false policyP715k20h20 20 20 85158 83342 5 1170475 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_55 : entry false policyP715k20h20 20 20 83342 81947 5 1157963 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_56 : entry false policyP715k20h20 20 20 81947 80951 5 1148257 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_57 : entry false policyP715k20h20 20 20 80951 80236 5 1141277 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_58 : entry false policyP715k20h20 20 20 80236 79708 5 1136241 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_59 : entry false policyP715k20h20 20 20 79708 79315 5 1132507 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_60 : entry false policyP715k20h20 20 20 79315 79028 5 1129719 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_61 : entry false policyP715k20h20 20 20 79028 78783 5 1127679 142806 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_63 : entry false policyP715k20h20 20 20 78783 77660 5 1125935 142806 157619 = true := by
  decide +kernel

private theorem partP715k20h20_64 : entry false policyP715k20h20 20 20 77660 76012 5 1117902 142806 157619 = true := by
  decide +kernel

private theorem partP715k20h20_65 : entry false policyP715k20h20 20 20 76012 73664 5 1106012 142806 157619 = true := by
  decide +kernel

private theorem partP715k20h20_66 : entry false policyP715k20h20 20 20 73664 69710 5 1088846 142806 157619 = true := by
  decide +kernel

private theorem partP715k20h20_67 : entry false policyP715k20h20 20 20 69710 62799 5 1059308 142806 157619 = true := by
  decide +kernel

private theorem chainP715k20h20_68 : ChainAt false policyP715k20h20 20 20 62799 142806 157619 :=
  ChainAt.close (by decide +kernel : min 157619 (Maple.exteriorCost 62799) < 142806)

private theorem chainP715k20h20_64 : ChainAt false policyP715k20h20 20 20 77660 142806 157619 :=
  ChainAt.cons partP715k20h20_64 (ChainAt.cons partP715k20h20_65 (ChainAt.cons partP715k20h20_66 (ChainAt.cons partP715k20h20_67 (chainP715k20h20_68))))

private theorem partP715k20h20_69 : entry false policyP715k20h20 20 20 78783 76783 5 1125935 157619 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_70 : entry false policyP715k20h20 20 20 76783 73758 5 1111590 157619 1000000 = true := by
  decide +kernel

private theorem partP715k20h20_71 : entry false policyP715k20h20 20 20 73758 67472 5 1089538 157619 1000000 = true := by
  decide +kernel

private theorem chainP715k20h20_72 : ChainAt false policyP715k20h20 20 20 67472 157619 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 67472) < 157619)

private theorem chainP715k20h20_70 : ChainAt false policyP715k20h20 20 20 76783 157619 1000000 :=
  ChainAt.cons partP715k20h20_70 (ChainAt.cons partP715k20h20_71 (chainP715k20h20_72))

private theorem chainP715k20h20_62 : ChainAt false policyP715k20h20 20 20 78783 142806 1000000 :=
  ChainAt.split (mid:=157619) (ChainAt.cons partP715k20h20_63 (chainP715k20h20_64)) (ChainAt.cons partP715k20h20_69 (chainP715k20h20_70))

private theorem chainP715k20h20_28 : ChainAt false policyP715k20h20 20 20 85158 97627 1000000 :=
  ChainAt.split (mid:=142806) (ChainAt.cons partP715k20h20_29 (ChainAt.cons partP715k20h20_30 (ChainAt.cons partP715k20h20_31 (ChainAt.cons partP715k20h20_32 (chainP715k20h20_33))))) (ChainAt.cons partP715k20h20_54 (ChainAt.cons partP715k20h20_55 (ChainAt.cons partP715k20h20_56 (ChainAt.cons partP715k20h20_57 (ChainAt.cons partP715k20h20_58 (ChainAt.cons partP715k20h20_59 (ChainAt.cons partP715k20h20_60 (ChainAt.cons partP715k20h20_61 (chainP715k20h20_62)))))))))

private theorem chainP715k20h20_25 : ChainAt false policyP715k20h20 20 20 86849 97627 1000000 :=
  ChainAt.cons partP715k20h20_25 (ChainAt.cons partP715k20h20_26 (ChainAt.cons partP715k20h20_27 (chainP715k20h20_28)))

private theorem chainP715k20h20_11 : ChainAt false policyP715k20h20 20 20 88096 0 1000000 :=
  ChainAt.split (mid:=97627) (ChainAt.cons partP715k20h20_12 (chainP715k20h20_13)) (ChainAt.cons partP715k20h20_24 (chainP715k20h20_25))

private theorem coverP715k20h20 : Covers false policyP715k20h20 20 20 :=
  ChainAt.cons partP715k20h20_0 (ChainAt.cons partP715k20h20_1 (ChainAt.cons partP715k20h20_2 (ChainAt.cons partP715k20h20_3 (ChainAt.cons partP715k20h20_4 (ChainAt.cons partP715k20h20_5 (ChainAt.cons partP715k20h20_6 (ChainAt.cons partP715k20h20_7 (ChainAt.cons partP715k20h20_8 (ChainAt.cons partP715k20h20_9 (ChainAt.cons partP715k20h20_10 (chainP715k20h20_11)))))))))))

theorem rangeP715k20h20 : Section false 715 727 20 20 :=
  section_of (p:=9500) (u:=98823) (P:=42490) coverP715k20h20 tollP715k20h20 gainP715k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
