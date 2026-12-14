module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 697 to 702, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP697k20h20 : Mid.Policy := ⟨697, 702, 8, 5, 9697, 99297, false⟩

private theorem gainP697k20h20 : WorstPoint.Gram.checkGain false 20 42540 697 6 = true := by
  decide +kernel

private theorem tollP697k20h20 : WorstPoint.hitToll policyP697k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP697k20h20_0 : entry false policyP697k20h20 20 20 254000 151189 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_1 : entry false policyP697k20h20 20 20 151189 130512 5 1558523 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_2 : entry false policyP697k20h20 20 20 130512 121726 5 1448259 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_3 : entry false policyP697k20h20 20 20 121726 111934 5 1398773 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_4 : entry false policyP697k20h20 20 20 111934 105074 5 1341463 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_5 : entry false policyP697k20h20 20 20 105074 100689 5 1299807 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_6 : entry false policyP697k20h20 20 20 100689 98015 5 1272463 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_7 : entry false policyP697k20h20 20 20 98015 96558 5 1255495 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_8 : entry false policyP697k20h20 20 20 96558 95741 5 1246153 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_9 : entry false policyP697k20h20 20 20 95741 95330 5 1240883 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_10 : entry false policyP697k20h20 20 20 95330 94670 5 1238225 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_11 : entry false policyP697k20h20 20 20 94670 94336 5 1233941 0 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_13 : entry false policyP697k20h20 20 20 94336 89065 5 1231769 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_14 : entry false policyP697k20h20 20 20 89065 86623 5 1196953 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_15 : entry false policyP697k20h20 20 20 86623 85147 5 1180472 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_16 : entry false policyP697k20h20 20 20 85147 83253 5 1170400 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_17 : entry false policyP697k20h20 20 20 83253 80911 5 1157344 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_18 : entry false policyP697k20h20 20 20 80911 77885 5 1140996 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_19 : entry false policyP697k20h20 20 20 77885 73753 5 1119516 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_20 : entry false policyP697k20h20 20 20 73753 68383 5 1089502 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_21 : entry false policyP697k20h20 20 20 68383 61102 5 1049206 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_22 : entry false policyP697k20h20 20 20 61102 51502 5 991954 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_23 : entry false policyP697k20h20 20 20 51502 38246 4 910964 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_24 : entry false policyP697k20h20 20 20 38246 15794 4 785464 0 105457 = true := by
  decide +kernel

private theorem partP697k20h20_25 : entry false policyP697k20h20 20 20 15794 0 2 505898 0 105457 = true := by
  decide +kernel

private theorem chainP697k20h20_13 : ChainAt false policyP697k20h20 20 20 94336 0 105457 :=
  ChainAt.cons partP697k20h20_13 (ChainAt.cons partP697k20h20_14 (ChainAt.cons partP697k20h20_15 (ChainAt.cons partP697k20h20_16 (ChainAt.cons partP697k20h20_17 (ChainAt.cons partP697k20h20_18 (ChainAt.cons partP697k20h20_19 (ChainAt.cons partP697k20h20_20 (ChainAt.cons partP697k20h20_21 (ChainAt.cons partP697k20h20_22 (ChainAt.cons partP697k20h20_23 (ChainAt.cons partP697k20h20_24 (ChainAt.endAt partP697k20h20_25))))))))))))

private theorem partP697k20h20_26 : entry false policyP697k20h20 20 20 94336 93149 5 1231769 105457 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_27 : entry false policyP697k20h20 20 20 93149 92492 5 1224015 105457 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_28 : entry false policyP697k20h20 20 20 92492 92083 5 1219701 105457 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_29 : entry false policyP697k20h20 20 20 92083 91862 5 1217009 105457 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_31 : entry false policyP697k20h20 20 20 91862 89294 5 1215551 105457 155063 = true := by
  decide +kernel

private theorem partP697k20h20_32 : entry false policyP697k20h20 20 20 89294 87951 5 1198487 105457 155063 = true := by
  decide +kernel

private theorem partP697k20h20_33 : entry false policyP697k20h20 20 20 87951 87348 5 1189463 105457 155063 = true := by
  decide +kernel

private theorem partP697k20h20_34 : entry false policyP697k20h20 20 20 87348 87095 5 1185389 105457 155063 = true := by
  decide +kernel

private theorem partP697k20h20_36 : entry false policyP697k20h20 20 20 87095 85469 5 1183677 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_37 : entry false policyP697k20h20 20 20 85469 84001 5 1172604 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_38 : entry false policyP697k20h20 20 20 84001 82130 5 1162518 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_39 : entry false policyP697k20h20 20 20 82130 79712 5 1149534 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_40 : entry false policyP697k20h20 20 20 79712 76501 5 1132534 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_41 : entry false policyP697k20h20 20 20 76501 71973 5 1109554 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_42 : entry false policyP697k20h20 20 20 71973 65850 5 1076312 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_43 : entry false policyP697k20h20 20 20 65850 57279 5 1029652 105457 130260 = true := by
  decide +kernel

private theorem partP697k20h20_44 : entry false policyP697k20h20 20 20 57279 43517 5 960522 105457 130260 = true := by
  decide +kernel

private theorem chainP697k20h20_45 : ChainAt false policyP697k20h20 20 20 43517 105457 130260 :=
  ChainAt.close (by decide +kernel : min 130260 (Maple.exteriorCost 43517) < 105457)

private theorem chainP697k20h20_40 : ChainAt false policyP697k20h20 20 20 79712 105457 130260 :=
  ChainAt.cons partP697k20h20_40 (ChainAt.cons partP697k20h20_41 (ChainAt.cons partP697k20h20_42 (ChainAt.cons partP697k20h20_43 (ChainAt.cons partP697k20h20_44 (chainP697k20h20_45)))))

private theorem partP697k20h20_46 : entry false policyP697k20h20 20 20 87095 85994 5 1183677 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_47 : entry false policyP697k20h20 20 20 85994 85268 5 1176191 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_48 : entry false policyP697k20h20 20 20 85268 84682 5 1171228 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_49 : entry false policyP697k20h20 20 20 84682 83914 5 1167208 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_50 : entry false policyP697k20h20 20 20 83914 82933 5 1161918 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_51 : entry false policyP697k20h20 20 20 82933 81678 5 1155124 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_52 : entry false policyP697k20h20 20 20 81678 80026 5 1146376 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_53 : entry false policyP697k20h20 20 20 80026 77775 5 1134756 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_54 : entry false policyP697k20h20 20 20 77775 74310 5 1118728 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_55 : entry false policyP697k20h20 20 20 74310 69551 5 1093596 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_56 : entry false policyP697k20h20 20 20 69551 62344 5 1058102 130260 155063 = true := by
  decide +kernel

private theorem partP697k20h20_57 : entry false policyP697k20h20 20 20 62344 48638 5 1001952 130260 155063 = true := by
  decide +kernel

private theorem chainP697k20h20_58 : ChainAt false policyP697k20h20 20 20 48638 130260 155063 :=
  ChainAt.close (by decide +kernel : min 155063 (Maple.exteriorCost 48638) < 130260)

private theorem chainP697k20h20_50 : ChainAt false policyP697k20h20 20 20 83914 130260 155063 :=
  ChainAt.cons partP697k20h20_50 (ChainAt.cons partP697k20h20_51 (ChainAt.cons partP697k20h20_52 (ChainAt.cons partP697k20h20_53 (ChainAt.cons partP697k20h20_54 (ChainAt.cons partP697k20h20_55 (ChainAt.cons partP697k20h20_56 (ChainAt.cons partP697k20h20_57 (chainP697k20h20_58))))))))

private theorem chainP697k20h20_35 : ChainAt false policyP697k20h20 20 20 87095 105457 155063 :=
  ChainAt.split (mid:=130260) (ChainAt.cons partP697k20h20_36 (ChainAt.cons partP697k20h20_37 (ChainAt.cons partP697k20h20_38 (ChainAt.cons partP697k20h20_39 (chainP697k20h20_40))))) (ChainAt.cons partP697k20h20_46 (ChainAt.cons partP697k20h20_47 (ChainAt.cons partP697k20h20_48 (ChainAt.cons partP697k20h20_49 (chainP697k20h20_50)))))

private theorem partP697k20h20_59 : entry false policyP697k20h20 20 20 91862 90070 5 1215551 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_60 : entry false policyP697k20h20 20 20 90070 88866 5 1203669 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_61 : entry false policyP697k20h20 20 20 88866 87885 5 1195619 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_62 : entry false policyP697k20h20 20 20 87885 87188 5 1189019 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_63 : entry false policyP697k20h20 20 20 87188 86738 5 1184307 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_64 : entry false policyP697k20h20 20 20 86738 86203 5 1181255 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_65 : entry false policyP697k20h20 20 20 86203 85821 5 1177615 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_66 : entry false policyP697k20h20 20 20 85821 85541 5 1175011 155063 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_68 : entry false policyP697k20h20 20 20 85541 84304 5 1173097 155063 171996 = true := by
  decide +kernel

private theorem partP697k20h20_69 : entry false policyP697k20h20 20 20 84304 83100 5 1164608 155063 171996 = true := by
  decide +kernel

private theorem partP697k20h20_70 : entry false policyP697k20h20 20 20 83100 81424 5 1156284 155063 171996 = true := by
  decide +kernel

private theorem partP697k20h20_71 : entry false policyP697k20h20 20 20 81424 79091 5 1144596 155063 171996 = true := by
  decide +kernel

private theorem partP697k20h20_72 : entry false policyP697k20h20 20 20 79091 75682 5 1128126 155063 171996 = true := by
  decide +kernel

private theorem partP697k20h20_73 : entry false policyP697k20h20 20 20 75682 69543 5 1103616 155063 171996 = true := by
  decide +kernel

private theorem chainP697k20h20_74 : ChainAt false policyP697k20h20 20 20 69543 155063 171996 :=
  ChainAt.close (by decide +kernel : min 171996 (Maple.exteriorCost 69543) < 155063)

private theorem chainP697k20h20_68 : ChainAt false policyP697k20h20 20 20 85541 155063 171996 :=
  ChainAt.cons partP697k20h20_68 (ChainAt.cons partP697k20h20_69 (ChainAt.cons partP697k20h20_70 (ChainAt.cons partP697k20h20_71 (ChainAt.cons partP697k20h20_72 (ChainAt.cons partP697k20h20_73 (chainP697k20h20_74))))))

private theorem partP697k20h20_75 : entry false policyP697k20h20 20 20 85541 83449 5 1173097 171996 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_76 : entry false policyP697k20h20 20 20 83449 80843 5 1158702 171996 1000000 = true := by
  decide +kernel

private theorem partP697k20h20_77 : entry false policyP697k20h20 20 20 80843 76200 5 1140518 171996 1000000 = true := by
  decide +kernel

private theorem chainP697k20h20_78 : ChainAt false policyP697k20h20 20 20 76200 171996 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 76200) < 171996)

private theorem chainP697k20h20_75 : ChainAt false policyP697k20h20 20 20 85541 171996 1000000 :=
  ChainAt.cons partP697k20h20_75 (ChainAt.cons partP697k20h20_76 (ChainAt.cons partP697k20h20_77 (chainP697k20h20_78)))

private theorem chainP697k20h20_67 : ChainAt false policyP697k20h20 20 20 85541 155063 1000000 :=
  ChainAt.split (mid:=171996) (chainP697k20h20_68) (chainP697k20h20_75)

private theorem chainP697k20h20_30 : ChainAt false policyP697k20h20 20 20 91862 105457 1000000 :=
  ChainAt.split (mid:=155063) (ChainAt.cons partP697k20h20_31 (ChainAt.cons partP697k20h20_32 (ChainAt.cons partP697k20h20_33 (ChainAt.cons partP697k20h20_34 (chainP697k20h20_35))))) (ChainAt.cons partP697k20h20_59 (ChainAt.cons partP697k20h20_60 (ChainAt.cons partP697k20h20_61 (ChainAt.cons partP697k20h20_62 (ChainAt.cons partP697k20h20_63 (ChainAt.cons partP697k20h20_64 (ChainAt.cons partP697k20h20_65 (ChainAt.cons partP697k20h20_66 (chainP697k20h20_67)))))))))

private theorem chainP697k20h20_26 : ChainAt false policyP697k20h20 20 20 94336 105457 1000000 :=
  ChainAt.cons partP697k20h20_26 (ChainAt.cons partP697k20h20_27 (ChainAt.cons partP697k20h20_28 (ChainAt.cons partP697k20h20_29 (chainP697k20h20_30))))

private theorem chainP697k20h20_12 : ChainAt false policyP697k20h20 20 20 94336 0 1000000 :=
  ChainAt.split (mid:=105457) (chainP697k20h20_13) (chainP697k20h20_26)

private theorem coverP697k20h20 : Covers false policyP697k20h20 20 20 :=
  ChainAt.cons partP697k20h20_0 (ChainAt.cons partP697k20h20_1 (ChainAt.cons partP697k20h20_2 (ChainAt.cons partP697k20h20_3 (ChainAt.cons partP697k20h20_4 (ChainAt.cons partP697k20h20_5 (ChainAt.cons partP697k20h20_6 (ChainAt.cons partP697k20h20_7 (ChainAt.cons partP697k20h20_8 (ChainAt.cons partP697k20h20_9 (ChainAt.cons partP697k20h20_10 (ChainAt.cons partP697k20h20_11 (chainP697k20h20_12))))))))))))

theorem rangeP697k20h20 : Section false 697 702 20 20 :=
  section_of (p:=9697) (u:=99297) (P:=42540) coverP697k20h20 tollP697k20h20 gainP697k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
