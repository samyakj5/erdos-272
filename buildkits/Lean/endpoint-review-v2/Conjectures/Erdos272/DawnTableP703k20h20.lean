module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 703 to 714, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP703k20h20 : Mid.Policy := ⟨703, 714, 8, 5, 9641, 99185, false⟩

private theorem gainP703k20h20 : WorstPoint.Gram.checkGain false 20 42859 703 12 = true := by
  decide +kernel

private theorem tollP703k20h20 : WorstPoint.hitToll policyP703k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP703k20h20_0 : entry false policyP703k20h20 20 20 254000 151055 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_1 : entry false policyP703k20h20 20 20 151055 130010 5 1557833 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_2 : entry false policyP703k20h20 20 20 130010 121003 5 1445477 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_3 : entry false policyP703k20h20 20 20 121003 111123 5 1394621 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_4 : entry false policyP703k20h20 20 20 111123 104002 5 1336607 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_5 : entry false policyP703k20h20 20 20 104002 99494 5 1293175 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_6 : entry false policyP703k20h20 20 20 99494 96866 5 1264909 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_7 : entry false policyP703k20h20 20 20 96866 95297 5 1248135 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_8 : entry false policyP703k20h20 20 20 95297 94377 5 1238011 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_9 : entry false policyP703k20h20 20 20 94377 93893 5 1232035 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_10 : entry false policyP703k20h20 20 20 93893 93218 5 1228881 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_11 : entry false policyP703k20h20 20 20 93218 92903 5 1224467 0 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_13 : entry false policyP703k20h20 20 20 92903 87674 5 1222401 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_14 : entry false policyP703k20h20 20 20 87674 85288 5 1187593 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_15 : entry false policyP703k20h20 20 20 85288 84000 5 1171367 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_16 : entry false policyP703k20h20 20 20 84000 83083 5 1162512 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_17 : entry false policyP703k20h20 20 20 83083 81922 5 1156166 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_18 : entry false policyP703k20h20 20 20 81922 80424 5 1148082 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_19 : entry false policyP703k20h20 20 20 80424 78538 5 1137566 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_20 : entry false policyP703k20h20 20 20 78538 76138 5 1124186 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_21 : entry false policyP703k20h20 20 20 76138 72663 5 1106926 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_22 : entry false policyP703k20h20 20 20 72663 68089 5 1081444 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_23 : entry false policyP703k20h20 20 20 68089 61844 5 1046956 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_24 : entry false policyP703k20h20 20 20 61844 53473 5 997940 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_25 : entry false policyP703k20h20 20 20 53473 41960 5 928170 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_26 : entry false policyP703k20h20 20 20 41960 23285 4 822566 0 103646 = true := by
  decide +kernel

private theorem partP703k20h20_27 : entry false policyP703k20h20 20 20 23285 0 3 613578 0 103646 = true := by
  decide +kernel

private theorem chainP703k20h20_13 : ChainAt false policyP703k20h20 20 20 92903 0 103646 :=
  ChainAt.cons partP703k20h20_13 (ChainAt.cons partP703k20h20_14 (ChainAt.cons partP703k20h20_15 (ChainAt.cons partP703k20h20_16 (ChainAt.cons partP703k20h20_17 (ChainAt.cons partP703k20h20_18 (ChainAt.cons partP703k20h20_19 (ChainAt.cons partP703k20h20_20 (ChainAt.cons partP703k20h20_21 (ChainAt.cons partP703k20h20_22 (ChainAt.cons partP703k20h20_23 (ChainAt.cons partP703k20h20_24 (ChainAt.cons partP703k20h20_25 (ChainAt.cons partP703k20h20_26 (ChainAt.endAt partP703k20h20_27))))))))))))))

private theorem partP703k20h20_28 : entry false policyP703k20h20 20 20 92903 91714 5 1222401 103646 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_29 : entry false policyP703k20h20 20 20 91714 91008 5 1214575 103646 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_30 : entry false policyP703k20h20 20 20 91008 90640 5 1209903 103646 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_31 : entry false policyP703k20h20 20 20 90640 90408 5 1207461 103646 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_33 : entry false policyP703k20h20 20 20 90408 87885 5 1205919 103646 152334 = true := by
  decide +kernel

private theorem partP703k20h20_34 : entry false policyP703k20h20 20 20 87885 86525 5 1189019 103646 152334 = true := by
  decide +kernel

private theorem partP703k20h20_35 : entry false policyP703k20h20 20 20 86525 85906 5 1179807 103646 152334 = true := by
  decide +kernel

private theorem partP703k20h20_36 : entry false policyP703k20h20 20 20 85906 85635 5 1175591 103646 152334 = true := by
  decide +kernel

private theorem partP703k20h20_38 : entry false policyP703k20h20 20 20 85635 84012 5 1173741 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_39 : entry false policyP703k20h20 20 20 84012 83147 5 1162595 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_40 : entry false policyP703k20h20 20 20 83147 82284 5 1156610 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_41 : entry false policyP703k20h20 20 20 82284 81158 5 1150608 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_42 : entry false policyP703k20h20 20 20 81158 79689 5 1142730 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_43 : entry false policyP703k20h20 20 20 79689 77663 5 1132370 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_44 : entry false policyP703k20h20 20 20 77663 74994 5 1117924 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_45 : entry false policyP703k20h20 20 20 74994 71083 5 1098602 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_46 : entry false policyP703k20h20 20 20 71083 65772 5 1069656 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_47 : entry false policyP703k20h20 20 20 65772 58266 5 1029044 103646 127990 = true := by
  decide +kernel

private theorem partP703k20h20_48 : entry false policyP703k20h20 20 20 58266 46686 5 968736 103646 127990 = true := by
  decide +kernel

private theorem chainP703k20h20_49 : ChainAt false policyP703k20h20 20 20 46686 103646 127990 :=
  ChainAt.close (by decide +kernel : min 127990 (Maple.exteriorCost 46686) < 103646)

private theorem chainP703k20h20_42 : ChainAt false policyP703k20h20 20 20 81158 103646 127990 :=
  ChainAt.cons partP703k20h20_42 (ChainAt.cons partP703k20h20_43 (ChainAt.cons partP703k20h20_44 (ChainAt.cons partP703k20h20_45 (ChainAt.cons partP703k20h20_46 (ChainAt.cons partP703k20h20_47 (ChainAt.cons partP703k20h20_48 (chainP703k20h20_49)))))))

private theorem partP703k20h20_50 : entry false policyP703k20h20 20 20 85635 84508 5 1173741 127990 152334 = true := by
  decide +kernel

private theorem partP703k20h20_51 : entry false policyP703k20h20 20 20 84508 83741 5 1166013 127990 152334 = true := by
  decide +kernel

private theorem partP703k20h20_52 : entry false policyP703k20h20 20 20 83741 83369 5 1160723 127990 152334 = true := by
  decide +kernel

private theorem partP703k20h20_54 : entry false policyP703k20h20 20 20 83369 82230 5 1158149 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_55 : entry false policyP703k20h20 20 20 82230 80803 5 1150232 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_56 : entry false policyP703k20h20 20 20 80803 78873 5 1140236 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_57 : entry false policyP703k20h20 20 20 78873 76183 5 1126574 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_58 : entry false policyP703k20h20 20 20 76183 72271 5 1107252 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_59 : entry false policyP703k20h20 20 20 72271 66774 5 1078532 127990 140162 = true := by
  decide +kernel

private theorem partP703k20h20_60 : entry false policyP703k20h20 20 20 66774 58414 5 1036828 127990 140162 = true := by
  decide +kernel

private theorem chainP703k20h20_61 : ChainAt false policyP703k20h20 20 20 58414 127990 140162 :=
  ChainAt.close (by decide +kernel : min 140162 (Maple.exteriorCost 58414) < 127990)

private theorem chainP703k20h20_54 : ChainAt false policyP703k20h20 20 20 83369 127990 140162 :=
  ChainAt.cons partP703k20h20_54 (ChainAt.cons partP703k20h20_55 (ChainAt.cons partP703k20h20_56 (ChainAt.cons partP703k20h20_57 (ChainAt.cons partP703k20h20_58 (ChainAt.cons partP703k20h20_59 (ChainAt.cons partP703k20h20_60 (chainP703k20h20_61)))))))

private theorem partP703k20h20_62 : entry false policyP703k20h20 20 20 83369 82220 5 1158149 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_63 : entry false policyP703k20h20 20 20 82220 81134 5 1150162 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_64 : entry false policyP703k20h20 20 20 81134 79657 5 1142562 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_65 : entry false policyP703k20h20 20 20 79657 77556 5 1132144 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_66 : entry false policyP703k20h20 20 20 77556 74643 5 1117156 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_67 : entry false policyP703k20h20 20 20 74643 70030 5 1096036 140162 152334 = true := by
  decide +kernel

private theorem partP703k20h20_68 : entry false policyP703k20h20 20 20 70030 62995 5 1061728 140162 152334 = true := by
  decide +kernel

private theorem chainP703k20h20_69 : ChainAt false policyP703k20h20 20 20 62995 140162 152334 :=
  ChainAt.close (by decide +kernel : min 152334 (Maple.exteriorCost 62995) < 140162)

private theorem chainP703k20h20_62 : ChainAt false policyP703k20h20 20 20 83369 140162 152334 :=
  ChainAt.cons partP703k20h20_62 (ChainAt.cons partP703k20h20_63 (ChainAt.cons partP703k20h20_64 (ChainAt.cons partP703k20h20_65 (ChainAt.cons partP703k20h20_66 (ChainAt.cons partP703k20h20_67 (ChainAt.cons partP703k20h20_68 (chainP703k20h20_69)))))))

private theorem chainP703k20h20_53 : ChainAt false policyP703k20h20 20 20 83369 127990 152334 :=
  ChainAt.split (mid:=140162) (chainP703k20h20_54) (chainP703k20h20_62)

private theorem chainP703k20h20_37 : ChainAt false policyP703k20h20 20 20 85635 103646 152334 :=
  ChainAt.split (mid:=127990) (ChainAt.cons partP703k20h20_38 (ChainAt.cons partP703k20h20_39 (ChainAt.cons partP703k20h20_40 (ChainAt.cons partP703k20h20_41 (chainP703k20h20_42))))) (ChainAt.cons partP703k20h20_50 (ChainAt.cons partP703k20h20_51 (ChainAt.cons partP703k20h20_52 (chainP703k20h20_53))))

private theorem partP703k20h20_70 : entry false policyP703k20h20 20 20 90408 88624 5 1205919 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_71 : entry false policyP703k20h20 20 20 88624 87376 5 1193993 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_72 : entry false policyP703k20h20 20 20 87376 86345 5 1185579 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_73 : entry false policyP703k20h20 20 20 86345 85630 5 1178583 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_74 : entry false policyP703k20h20 20 20 85630 85164 5 1173707 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_75 : entry false policyP703k20h20 20 20 85164 84592 5 1170517 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_76 : entry false policyP703k20h20 20 20 84592 84185 5 1166591 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_77 : entry false policyP703k20h20 20 20 84185 83892 5 1163789 152334 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_79 : entry false policyP703k20h20 20 20 83892 82671 5 1161767 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_80 : entry false policyP703k20h20 20 20 82671 81881 5 1153305 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_81 : entry false policyP703k20h20 20 20 81881 81089 5 1147796 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_82 : entry false policyP703k20h20 20 20 81089 79999 5 1142246 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_83 : entry false policyP703k20h20 20 20 79999 78446 5 1134564 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_84 : entry false policyP703k20h20 20 20 78446 76106 5 1123530 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_85 : entry false policyP703k20h20 20 20 76106 71986 5 1106694 152334 168604 = true := by
  decide +kernel

private theorem partP703k20h20_86 : entry false policyP703k20h20 20 20 71986 64311 5 1076410 152334 168604 = true := by
  decide +kernel

private theorem chainP703k20h20_87 : ChainAt false policyP703k20h20 20 20 64311 152334 168604 :=
  ChainAt.close (by decide +kernel : min 168604 (Maple.exteriorCost 64311) < 152334)

private theorem chainP703k20h20_79 : ChainAt false policyP703k20h20 20 20 83892 152334 168604 :=
  ChainAt.cons partP703k20h20_79 (ChainAt.cons partP703k20h20_80 (ChainAt.cons partP703k20h20_81 (ChainAt.cons partP703k20h20_82 (ChainAt.cons partP703k20h20_83 (ChainAt.cons partP703k20h20_84 (ChainAt.cons partP703k20h20_85 (ChainAt.cons partP703k20h20_86 (chainP703k20h20_87))))))))

private theorem partP703k20h20_88 : entry false policyP703k20h20 20 20 83892 81790 5 1161767 168604 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_89 : entry false policyP703k20h20 20 20 81790 79753 5 1147161 168604 1000000 = true := by
  decide +kernel

private theorem partP703k20h20_90 : entry false policyP703k20h20 20 20 79753 76150 5 1132824 168604 1000000 = true := by
  decide +kernel

private theorem chainP703k20h20_91 : ChainAt false policyP703k20h20 20 20 76150 168604 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 76150) < 168604)

private theorem chainP703k20h20_88 : ChainAt false policyP703k20h20 20 20 83892 168604 1000000 :=
  ChainAt.cons partP703k20h20_88 (ChainAt.cons partP703k20h20_89 (ChainAt.cons partP703k20h20_90 (chainP703k20h20_91)))

private theorem chainP703k20h20_78 : ChainAt false policyP703k20h20 20 20 83892 152334 1000000 :=
  ChainAt.split (mid:=168604) (chainP703k20h20_79) (chainP703k20h20_88)

private theorem chainP703k20h20_32 : ChainAt false policyP703k20h20 20 20 90408 103646 1000000 :=
  ChainAt.split (mid:=152334) (ChainAt.cons partP703k20h20_33 (ChainAt.cons partP703k20h20_34 (ChainAt.cons partP703k20h20_35 (ChainAt.cons partP703k20h20_36 (chainP703k20h20_37))))) (ChainAt.cons partP703k20h20_70 (ChainAt.cons partP703k20h20_71 (ChainAt.cons partP703k20h20_72 (ChainAt.cons partP703k20h20_73 (ChainAt.cons partP703k20h20_74 (ChainAt.cons partP703k20h20_75 (ChainAt.cons partP703k20h20_76 (ChainAt.cons partP703k20h20_77 (chainP703k20h20_78)))))))))

private theorem chainP703k20h20_28 : ChainAt false policyP703k20h20 20 20 92903 103646 1000000 :=
  ChainAt.cons partP703k20h20_28 (ChainAt.cons partP703k20h20_29 (ChainAt.cons partP703k20h20_30 (ChainAt.cons partP703k20h20_31 (chainP703k20h20_32))))

private theorem chainP703k20h20_12 : ChainAt false policyP703k20h20 20 20 92903 0 1000000 :=
  ChainAt.split (mid:=103646) (chainP703k20h20_13) (chainP703k20h20_28)

private theorem coverP703k20h20 : Covers false policyP703k20h20 20 20 :=
  ChainAt.cons partP703k20h20_0 (ChainAt.cons partP703k20h20_1 (ChainAt.cons partP703k20h20_2 (ChainAt.cons partP703k20h20_3 (ChainAt.cons partP703k20h20_4 (ChainAt.cons partP703k20h20_5 (ChainAt.cons partP703k20h20_6 (ChainAt.cons partP703k20h20_7 (ChainAt.cons partP703k20h20_8 (ChainAt.cons partP703k20h20_9 (ChainAt.cons partP703k20h20_10 (ChainAt.cons partP703k20h20_11 (chainP703k20h20_12))))))))))))

theorem rangeP703k20h20 : Section false 703 714 20 20 :=
  section_of (p:=9641) (u:=99185) (P:=42859) coverP703k20h20 tollP703k20h20 gainP703k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
