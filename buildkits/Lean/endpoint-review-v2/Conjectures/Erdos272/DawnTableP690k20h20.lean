module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 690 to 696, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP690k20h20 : Mid.Policy := ⟨690, 696, 8, 5, 9796, 99394, false⟩

private theorem gainP690k20h20 : WorstPoint.Gram.checkGain false 20 42491 690 7 = true := by
  decide +kernel

private theorem tollP690k20h20 : WorstPoint.hitToll policyP690k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP690k20h20_0 : entry false policyP690k20h20 20 20 254000 152433 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_1 : entry false policyP690k20h20 20 20 152433 132241 5 1564909 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_2 : entry false policyP690k20h20 20 20 132241 123607 5 1457801 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_3 : entry false policyP690k20h20 20 20 123607 114881 5 1409513 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_4 : entry false policyP690k20h20 20 20 114881 108182 5 1358965 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_5 : entry false policyP690k20h20 20 20 108182 103780 5 1318843 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_6 : entry false policyP690k20h20 20 20 103780 101157 5 1291799 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_7 : entry false policyP690k20h20 20 20 101157 99610 5 1275409 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_8 : entry false policyP690k20h20 20 20 99610 98816 5 1265645 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_9 : entry false policyP690k20h20 20 20 98816 98353 5 1260603 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_10 : entry false policyP690k20h20 20 20 98353 98117 5 1257653 0 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_12 : entry false policyP690k20h20 20 20 98117 92649 5 1256147 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_13 : entry false policyP690k20h20 20 20 92649 89962 5 1220733 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_14 : entry false policyP690k20h20 20 20 89962 88612 5 1202949 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_15 : entry false policyP690k20h20 20 20 88612 87783 5 1193912 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_16 : entry false policyP690k20h20 20 20 87783 86784 5 1188328 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_17 : entry false policyP690k20h20 20 20 86784 85385 5 1181566 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_18 : entry false policyP690k20h20 20 20 85385 83648 5 1172030 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_19 : entry false policyP690k20h20 20 20 83648 81498 5 1160080 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_20 : entry false policyP690k20h20 20 20 81498 78736 5 1145116 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_21 : entry false policyP690k20h20 20 20 78736 74916 5 1125598 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_22 : entry false policyP690k20h20 20 20 74916 70016 5 1098032 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_23 : entry false policyP690k20h20 20 20 70016 63684 5 1061622 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_24 : entry false policyP690k20h20 20 20 63684 55111 5 1012628 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_25 : entry false policyP690k20h20 20 20 55111 43672 4 942230 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_26 : entry false policyP690k20h20 20 20 43672 25012 4 839114 0 110279 = true := by
  decide +kernel

private theorem partP690k20h20_27 : entry false policyP690k20h20 20 20 25012 0 3 635808 0 110279 = true := by
  decide +kernel

private theorem chainP690k20h20_13 : ChainAt false policyP690k20h20 20 20 92649 0 110279 :=
  ChainAt.cons partP690k20h20_13 (ChainAt.cons partP690k20h20_14 (ChainAt.cons partP690k20h20_15 (ChainAt.cons partP690k20h20_16 (ChainAt.cons partP690k20h20_17 (ChainAt.cons partP690k20h20_18 (ChainAt.cons partP690k20h20_19 (ChainAt.cons partP690k20h20_20 (ChainAt.cons partP690k20h20_21 (ChainAt.cons partP690k20h20_22 (ChainAt.cons partP690k20h20_23 (ChainAt.cons partP690k20h20_24 (ChainAt.cons partP690k20h20_25 (ChainAt.cons partP690k20h20_26 (ChainAt.endAt partP690k20h20_27))))))))))))))

private theorem partP690k20h20_28 : entry false policyP690k20h20 20 20 98117 97029 5 1256147 110279 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_29 : entry false policyP690k20h20 20 20 97029 96361 5 1249181 110279 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_30 : entry false policyP690k20h20 20 20 96361 96014 5 1244885 110279 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_31 : entry false policyP690k20h20 20 20 96014 95360 5 1242647 110279 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_32 : entry false policyP690k20h20 20 20 95360 95021 5 1238419 110279 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_34 : entry false policyP690k20h20 20 20 95021 92354 5 1236221 110279 161466 = true := by
  decide +kernel

private theorem partP690k20h20_35 : entry false policyP690k20h20 20 20 92354 91135 5 1218795 110279 161466 = true := by
  decide +kernel

private theorem partP690k20h20_36 : entry false policyP690k20h20 20 20 91135 90522 5 1210745 110279 161466 = true := by
  decide +kernel

private theorem partP690k20h20_37 : entry false policyP690k20h20 20 20 90522 90279 5 1206677 110279 161466 = true := by
  decide +kernel

private theorem partP690k20h20_38 : entry false policyP690k20h20 20 20 90279 90005 5 1205061 110279 161466 = true := by
  decide +kernel

private theorem partP690k20h20_40 : entry false policyP690k20h20 20 20 90005 88402 5 1203235 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_41 : entry false policyP690k20h20 20 20 88402 87645 5 1192501 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_42 : entry false policyP690k20h20 20 20 87645 86857 5 1187396 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_43 : entry false policyP690k20h20 20 20 86857 85777 5 1182062 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_44 : entry false policyP690k20h20 20 20 85777 84403 5 1174710 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_45 : entry false policyP690k20h20 20 20 84403 82680 5 1165288 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_46 : entry false policyP690k20h20 20 20 82680 80480 5 1153366 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_47 : entry false policyP690k20h20 20 20 80480 77548 5 1137960 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_48 : entry false policyP690k20h20 20 20 77548 73360 5 1117098 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_49 : entry false policyP690k20h20 20 20 73360 67773 5 1086604 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_50 : entry false policyP690k20h20 20 20 67773 59890 5 1044530 110279 135872 = true := by
  decide +kernel

private theorem partP690k20h20_51 : entry false policyP690k20h20 20 20 59890 47389 5 982098 110279 135872 = true := by
  decide +kernel

private theorem chainP690k20h20_52 : ChainAt false policyP690k20h20 20 20 47389 110279 135872 :=
  ChainAt.close (by decide +kernel : min 135872 (Maple.exteriorCost 47389) < 110279)

private theorem chainP690k20h20_43 : ChainAt false policyP690k20h20 20 20 86857 110279 135872 :=
  ChainAt.cons partP690k20h20_43 (ChainAt.cons partP690k20h20_44 (ChainAt.cons partP690k20h20_45 (ChainAt.cons partP690k20h20_46 (ChainAt.cons partP690k20h20_47 (ChainAt.cons partP690k20h20_48 (ChainAt.cons partP690k20h20_49 (ChainAt.cons partP690k20h20_50 (ChainAt.cons partP690k20h20_51 (chainP690k20h20_52)))))))))

private theorem partP690k20h20_53 : entry false policyP690k20h20 20 20 90005 88982 5 1203235 135872 161466 = true := by
  decide +kernel

private theorem partP690k20h20_54 : entry false policyP690k20h20 20 20 88982 88427 5 1196397 135872 161466 = true := by
  decide +kernel

private theorem partP690k20h20_55 : entry false policyP690k20h20 20 20 88427 88145 5 1192669 135872 161466 = true := by
  decide +kernel

private theorem partP690k20h20_57 : entry false policyP690k20h20 20 20 88145 86971 5 1190771 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_58 : entry false policyP690k20h20 20 20 86971 85708 5 1182834 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_59 : entry false policyP690k20h20 20 20 85708 84045 5 1174238 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_60 : entry false policyP690k20h20 20 20 84045 81879 5 1162822 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_61 : entry false policyP690k20h20 20 20 81879 78982 5 1147782 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_62 : entry false policyP690k20h20 20 20 78982 74922 5 1127350 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_63 : entry false policyP690k20h20 20 20 74922 69074 5 1098076 135872 148669 = true := by
  decide +kernel

private theorem partP690k20h20_64 : entry false policyP690k20h20 20 20 69074 60235 5 1054478 135872 148669 = true := by
  decide +kernel

private theorem chainP690k20h20_65 : ChainAt false policyP690k20h20 20 20 60235 135872 148669 :=
  ChainAt.close (by decide +kernel : min 148669 (Maple.exteriorCost 60235) < 135872)

private theorem partP690k20h20_66 : entry false policyP690k20h20 20 20 88145 87012 5 1190771 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_67 : entry false policyP690k20h20 20 20 87012 86005 5 1183112 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_68 : entry false policyP690k20h20 20 20 86005 84720 5 1176266 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_69 : entry false policyP690k20h20 20 20 84720 83031 5 1167470 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_70 : entry false policyP690k20h20 20 20 83031 80760 5 1155806 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_71 : entry false policyP690k20h20 20 20 80760 77547 5 1139934 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_72 : entry false policyP690k20h20 20 20 77547 72626 5 1117092 148669 161466 = true := by
  decide +kernel

private theorem partP690k20h20_73 : entry false policyP690k20h20 20 20 72626 64783 5 1081170 148669 161466 = true := by
  decide +kernel

private theorem chainP690k20h20_74 : ChainAt false policyP690k20h20 20 20 64783 148669 161466 :=
  ChainAt.close (by decide +kernel : min 161466 (Maple.exteriorCost 64783) < 148669)

private theorem chainP690k20h20_56 : ChainAt false policyP690k20h20 20 20 88145 135872 161466 :=
  ChainAt.split (mid:=148669) (ChainAt.cons partP690k20h20_57 (ChainAt.cons partP690k20h20_58 (ChainAt.cons partP690k20h20_59 (ChainAt.cons partP690k20h20_60 (ChainAt.cons partP690k20h20_61 (ChainAt.cons partP690k20h20_62 (ChainAt.cons partP690k20h20_63 (ChainAt.cons partP690k20h20_64 (chainP690k20h20_65))))))))) (ChainAt.cons partP690k20h20_66 (ChainAt.cons partP690k20h20_67 (ChainAt.cons partP690k20h20_68 (ChainAt.cons partP690k20h20_69 (ChainAt.cons partP690k20h20_70 (ChainAt.cons partP690k20h20_71 (ChainAt.cons partP690k20h20_72 (ChainAt.cons partP690k20h20_73 (chainP690k20h20_74)))))))))

private theorem chainP690k20h20_39 : ChainAt false policyP690k20h20 20 20 90005 110279 161466 :=
  ChainAt.split (mid:=135872) (ChainAt.cons partP690k20h20_40 (ChainAt.cons partP690k20h20_41 (ChainAt.cons partP690k20h20_42 (chainP690k20h20_43)))) (ChainAt.cons partP690k20h20_53 (ChainAt.cons partP690k20h20_54 (ChainAt.cons partP690k20h20_55 (chainP690k20h20_56))))

private theorem partP690k20h20_75 : entry false policyP690k20h20 20 20 95021 93202 5 1236221 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_76 : entry false policyP690k20h20 20 20 93202 92039 5 1224363 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_77 : entry false policyP690k20h20 20 20 92039 91156 5 1216719 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_78 : entry false policyP690k20h20 20 20 91156 90548 5 1210885 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_79 : entry false policyP690k20h20 20 20 90548 90152 5 1206849 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_80 : entry false policyP690k20h20 20 20 90152 89691 5 1204215 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_81 : entry false policyP690k20h20 20 20 89691 89376 5 1201141 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_82 : entry false policyP690k20h20 20 20 89376 89148 5 1199035 161466 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_84 : entry false policyP690k20h20 20 20 89148 87955 5 1197509 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_85 : entry false policyP690k20h20 20 20 87955 87244 5 1189491 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_86 : entry false policyP690k20h20 20 20 87244 86577 5 1184685 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_87 : entry false policyP690k20h20 20 20 86577 85946 5 1180160 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_88 : entry false policyP690k20h20 20 20 85946 85114 5 1175862 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_89 : entry false policyP690k20h20 20 20 85114 83943 5 1170174 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_90 : entry false policyP690k20h20 20 20 83943 82291 5 1162118 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_91 : entry false policyP690k20h20 20 20 82291 79980 5 1150658 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_92 : entry false policyP690k20h20 20 20 79980 76147 5 1134430 161466 179670 = true := by
  decide +kernel

private theorem partP690k20h20_93 : entry false policyP690k20h20 20 20 76147 68893 5 1106990 161466 179670 = true := by
  decide +kernel

private theorem chainP690k20h20_94 : ChainAt false policyP690k20h20 20 20 68893 161466 179670 :=
  ChainAt.close (by decide +kernel : min 179670 (Maple.exteriorCost 68893) < 161466)

private theorem chainP690k20h20_84 : ChainAt false policyP690k20h20 20 20 89148 161466 179670 :=
  ChainAt.cons partP690k20h20_84 (ChainAt.cons partP690k20h20_85 (ChainAt.cons partP690k20h20_86 (ChainAt.cons partP690k20h20_87 (ChainAt.cons partP690k20h20_88 (ChainAt.cons partP690k20h20_89 (ChainAt.cons partP690k20h20_90 (ChainAt.cons partP690k20h20_91 (ChainAt.cons partP690k20h20_92 (ChainAt.cons partP690k20h20_93 (chainP690k20h20_94))))))))))

private theorem partP690k20h20_95 : entry false policyP690k20h20 20 20 89148 87086 5 1197509 179670 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_96 : entry false policyP690k20h20 20 20 87086 85015 5 1183615 179670 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_97 : entry false policyP690k20h20 20 20 85015 82050 5 1169494 179670 1000000 = true := by
  decide +kernel

private theorem partP690k20h20_98 : entry false policyP690k20h20 20 20 82050 76766 5 1148976 179670 1000000 = true := by
  decide +kernel

private theorem chainP690k20h20_99 : ChainAt false policyP690k20h20 20 20 76766 179670 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 76766) < 179670)

private theorem chainP690k20h20_95 : ChainAt false policyP690k20h20 20 20 89148 179670 1000000 :=
  ChainAt.cons partP690k20h20_95 (ChainAt.cons partP690k20h20_96 (ChainAt.cons partP690k20h20_97 (ChainAt.cons partP690k20h20_98 (chainP690k20h20_99))))

private theorem chainP690k20h20_83 : ChainAt false policyP690k20h20 20 20 89148 161466 1000000 :=
  ChainAt.split (mid:=179670) (chainP690k20h20_84) (chainP690k20h20_95)

private theorem chainP690k20h20_33 : ChainAt false policyP690k20h20 20 20 95021 110279 1000000 :=
  ChainAt.split (mid:=161466) (ChainAt.cons partP690k20h20_34 (ChainAt.cons partP690k20h20_35 (ChainAt.cons partP690k20h20_36 (ChainAt.cons partP690k20h20_37 (ChainAt.cons partP690k20h20_38 (chainP690k20h20_39)))))) (ChainAt.cons partP690k20h20_75 (ChainAt.cons partP690k20h20_76 (ChainAt.cons partP690k20h20_77 (ChainAt.cons partP690k20h20_78 (ChainAt.cons partP690k20h20_79 (ChainAt.cons partP690k20h20_80 (ChainAt.cons partP690k20h20_81 (ChainAt.cons partP690k20h20_82 (chainP690k20h20_83)))))))))

private theorem chainP690k20h20_29 : ChainAt false policyP690k20h20 20 20 97029 110279 1000000 :=
  ChainAt.cons partP690k20h20_29 (ChainAt.cons partP690k20h20_30 (ChainAt.cons partP690k20h20_31 (ChainAt.cons partP690k20h20_32 (chainP690k20h20_33))))

private theorem chainP690k20h20_11 : ChainAt false policyP690k20h20 20 20 98117 0 1000000 :=
  ChainAt.split (mid:=110279) (ChainAt.cons partP690k20h20_12 (chainP690k20h20_13)) (ChainAt.cons partP690k20h20_28 (chainP690k20h20_29))

private theorem coverP690k20h20 : Covers false policyP690k20h20 20 20 :=
  ChainAt.cons partP690k20h20_0 (ChainAt.cons partP690k20h20_1 (ChainAt.cons partP690k20h20_2 (ChainAt.cons partP690k20h20_3 (ChainAt.cons partP690k20h20_4 (ChainAt.cons partP690k20h20_5 (ChainAt.cons partP690k20h20_6 (ChainAt.cons partP690k20h20_7 (ChainAt.cons partP690k20h20_8 (ChainAt.cons partP690k20h20_9 (ChainAt.cons partP690k20h20_10 (chainP690k20h20_11)))))))))))

theorem rangeP690k20h20 : Section false 690 696 20 20 :=
  section_of (p:=9796) (u:=99394) (P:=42491) coverP690k20h20 tollP690k20h20 gainP690k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
