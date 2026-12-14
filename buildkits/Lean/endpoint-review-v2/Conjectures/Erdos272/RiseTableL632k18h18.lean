module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 632 to 639, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL632k18h18 : Mid.Policy := ⟨632, 639, 8, 5, 9967, 102350, false⟩

private theorem gainL632k18h18 : WorstPoint.Gram.checkGain true 17 43241 632 8 = true := by
  decide +kernel

private theorem tollL632k18h18 : WorstPoint.hitToll policyL632k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL632k18h18_0 : entry false policyL632k18h18 18 18 254000 152887 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_1 : entry false policyL632k18h18 18 18 152887 134551 4 1567233 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_2 : entry false policyL632k18h18 18 18 134551 125248 4 1470449 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_3 : entry false policyL632k18h18 18 18 125248 120714 4 1418817 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_4 : entry false policyL632k18h18 18 18 120714 112711 4 1392959 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_5 : entry false policyL632k18h18 18 18 112711 106550 4 1346101 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_6 : entry false policyL632k18h18 18 18 106550 102639 4 1308881 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_7 : entry false policyL632k18h18 18 18 102639 100331 4 1284695 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_8 : entry false policyL632k18h18 18 18 100331 98885 4 1270205 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_9 : entry false policyL632k18h18 18 18 98885 97626 5 1261041 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_10 : entry false policyL632k18h18 18 18 97626 96766 5 1253009 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_11 : entry false policyL632k18h18 18 18 96766 96163 5 1247491 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_12 : entry false policyL632k18h18 18 18 96163 95775 5 1243609 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_13 : entry false policyL632k18h18 18 18 95775 95519 5 1241103 0 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_15 : entry false policyL632k18h18 18 18 95519 89428 5 1239447 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_16 : entry false policyL632k18h18 18 18 89428 85677 5 1199383 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_17 : entry false policyL632k18h18 18 18 85677 83211 5 1174027 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_18 : entry false policyL632k18h18 18 18 83211 81785 5 1157055 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_19 : entry false policyL632k18h18 18 18 81785 80929 5 1147125 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_20 : entry false policyL632k18h18 18 18 80929 80444 5 1141123 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_21 : entry false policyL632k18h18 18 18 80444 80184 5 1137709 0 106960 = true := by
  decide +kernel

private theorem partL632k18h18_23 : entry false policyL632k18h18 18 18 80184 76859 5 1135873 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_24 : entry false policyL632k18h18 18 18 76859 74592 5 1112141 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_25 : entry false policyL632k18h18 18 18 74592 73270 5 1095663 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_26 : entry false policyL632k18h18 18 18 73270 72476 5 1085939 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_27 : entry false policyL632k18h18 18 18 72476 72011 5 1080057 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_28 : entry false policyL632k18h18 18 18 72011 71746 5 1076597 0 53480 = true := by
  decide +kernel

private theorem partL632k18h18_30 : entry false policyL632k18h18 18 18 71746 69757 5 1074619 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_31 : entry false policyL632k18h18 18 18 69757 68452 5 1059665 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_32 : entry false policyL632k18h18 18 18 68452 66311 4 1049734 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_33 : entry false policyL632k18h18 18 18 66311 62814 4 1033238 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_34 : entry false policyL632k18h18 18 18 62814 56990 4 1005710 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_35 : entry false policyL632k18h18 18 18 56990 47284 4 958104 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_36 : entry false policyL632k18h18 18 18 47284 30677 4 872996 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_37 : entry false policyL632k18h18 18 18 30677 1317 4 703796 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_38 : entry false policyL632k18h18 18 18 1317 0 2 148362 0 26740 = true := by
  decide +kernel

private theorem partL632k18h18_39 : entry false policyL632k18h18 18 18 71746 69926 5 1024605 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_40 : entry false policyL632k18h18 18 18 69926 68716 5 1009445 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_41 : entry false policyL632k18h18 18 18 68716 67349 4 999228 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_42 : entry false policyL632k18h18 18 18 67349 65130 4 987554 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_43 : entry false policyL632k18h18 18 18 65130 61459 4 968284 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_44 : entry false policyL632k18h18 18 18 61459 55412 4 935478 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_45 : entry false policyL632k18h18 18 18 55412 45375 4 878588 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_46 : entry false policyL632k18h18 18 18 45375 28346 4 774274 26740 53480 = true := by
  decide +kernel

private theorem partL632k18h18_47 : entry false policyL632k18h18 18 18 28346 0 4 549100 26740 53480 = true := by
  decide +kernel

private theorem chainL632k18h18_29 : ChainAt false policyL632k18h18 18 18 71746 0 53480 :=
  ChainAt.split (mid:=26740) (ChainAt.cons partL632k18h18_30 (ChainAt.cons partL632k18h18_31 (ChainAt.cons partL632k18h18_32 (ChainAt.cons partL632k18h18_33 (ChainAt.cons partL632k18h18_34 (ChainAt.cons partL632k18h18_35 (ChainAt.cons partL632k18h18_36 (ChainAt.cons partL632k18h18_37 (ChainAt.endAt partL632k18h18_38))))))))) (ChainAt.cons partL632k18h18_39 (ChainAt.cons partL632k18h18_40 (ChainAt.cons partL632k18h18_41 (ChainAt.cons partL632k18h18_42 (ChainAt.cons partL632k18h18_43 (ChainAt.cons partL632k18h18_44 (ChainAt.cons partL632k18h18_45 (ChainAt.cons partL632k18h18_46 (ChainAt.endAt partL632k18h18_47)))))))))

private theorem chainL632k18h18_27 : ChainAt false policyL632k18h18 18 18 72476 0 53480 :=
  ChainAt.cons partL632k18h18_27 (ChainAt.cons partL632k18h18_28 (chainL632k18h18_29))

private theorem partL632k18h18_48 : entry false policyL632k18h18 18 18 80184 77284 5 1041045 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_49 : entry false policyL632k18h18 18 18 77284 75144 5 1015781 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_50 : entry false policyL632k18h18 18 18 75144 73736 5 996675 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_51 : entry false policyL632k18h18 18 18 73736 72807 5 983877 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_52 : entry false policyL632k18h18 18 18 72807 72179 5 975329 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_53 : entry false policyL632k18h18 18 18 72179 71814 5 969501 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_54 : entry false policyL632k18h18 18 18 71814 71578 5 966097 53480 106960 = true := by
  decide +kernel

private theorem partL632k18h18_56 : entry false policyL632k18h18 18 18 71578 69661 5 963889 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_57 : entry false policyL632k18h18 18 18 69661 68263 5 945731 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_58 : entry false policyL632k18h18 18 18 68263 66896 4 932236 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_59 : entry false policyL632k18h18 18 18 66896 64703 4 918824 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_60 : entry false policyL632k18h18 18 18 64703 61109 4 896830 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_61 : entry false policyL632k18h18 18 18 61109 55191 4 859390 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_62 : entry false policyL632k18h18 18 18 55191 45309 4 793284 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_63 : entry false policyL632k18h18 18 18 45309 28409 4 665628 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_64 : entry false policyL632k18h18 18 18 28409 0 4 305468 53480 80220 = true := by
  decide +kernel

private theorem partL632k18h18_65 : entry false policyL632k18h18 18 18 71578 68925 5 891123 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_66 : entry false policyL632k18h18 18 18 68925 66829 5 861339 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_67 : entry false policyL632k18h18 18 18 66829 64478 4 836876 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_68 : entry false policyL632k18h18 18 18 64478 60568 4 808334 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_69 : entry false policyL632k18h18 18 18 60568 54054 4 757838 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_70 : entry false policyL632k18h18 18 18 54054 42879 4 662484 80220 106960 = true := by
  decide +kernel

private theorem partL632k18h18_71 : entry false policyL632k18h18 18 18 42879 20712 5 428302 80220 106960 = true := by
  decide +kernel

private theorem chainL632k18h18_72 : ChainAt false policyL632k18h18 18 18 20712 80220 106960 :=
  ChainAt.close (by decide +kernel : min 106960 (Maple.exteriorCost 20712) < 80220)

private theorem chainL632k18h18_55 : ChainAt false policyL632k18h18 18 18 71578 53480 106960 :=
  ChainAt.split (mid:=80220) (ChainAt.cons partL632k18h18_56 (ChainAt.cons partL632k18h18_57 (ChainAt.cons partL632k18h18_58 (ChainAt.cons partL632k18h18_59 (ChainAt.cons partL632k18h18_60 (ChainAt.cons partL632k18h18_61 (ChainAt.cons partL632k18h18_62 (ChainAt.cons partL632k18h18_63 (ChainAt.endAt partL632k18h18_64))))))))) (ChainAt.cons partL632k18h18_65 (ChainAt.cons partL632k18h18_66 (ChainAt.cons partL632k18h18_67 (ChainAt.cons partL632k18h18_68 (ChainAt.cons partL632k18h18_69 (ChainAt.cons partL632k18h18_70 (ChainAt.cons partL632k18h18_71 (chainL632k18h18_72))))))))

private theorem chainL632k18h18_52 : ChainAt false policyL632k18h18 18 18 72807 53480 106960 :=
  ChainAt.cons partL632k18h18_52 (ChainAt.cons partL632k18h18_53 (ChainAt.cons partL632k18h18_54 (chainL632k18h18_55)))

private theorem chainL632k18h18_22 : ChainAt false policyL632k18h18 18 18 80184 0 106960 :=
  ChainAt.split (mid:=53480) (ChainAt.cons partL632k18h18_23 (ChainAt.cons partL632k18h18_24 (ChainAt.cons partL632k18h18_25 (ChainAt.cons partL632k18h18_26 (chainL632k18h18_27))))) (ChainAt.cons partL632k18h18_48 (ChainAt.cons partL632k18h18_49 (ChainAt.cons partL632k18h18_50 (ChainAt.cons partL632k18h18_51 (chainL632k18h18_52)))))

private theorem partL632k18h18_73 : entry false policyL632k18h18 18 18 95519 90020 5 1064699 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_74 : entry false policyL632k18h18 18 18 90020 85210 5 1011101 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_75 : entry false policyL632k18h18 18 18 85210 80960 5 961059 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_76 : entry false policyL632k18h18 18 18 80960 77237 5 913859 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_77 : entry false policyL632k18h18 18 18 77237 73639 5 869713 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_78 : entry false policyL632k18h18 18 18 73639 70297 5 824005 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_79 : entry false policyL632k18h18 18 18 70297 66955 5 778223 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_80 : entry false policyL632k18h18 18 18 66955 63678 5 728357 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_81 : entry false policyL632k18h18 18 18 63678 58182 5 674210 106960 1000000 = true := by
  decide +kernel

private theorem partL632k18h18_82 : entry false policyL632k18h18 18 18 58182 47056 5 564962 106960 1000000 = true := by
  decide +kernel

private theorem chainL632k18h18_83 : ChainAt false policyL632k18h18 18 18 47056 106960 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47056) < 106960)

private theorem chainL632k18h18_14 : ChainAt false policyL632k18h18 18 18 95519 0 1000000 :=
  ChainAt.split (mid:=106960) (ChainAt.cons partL632k18h18_15 (ChainAt.cons partL632k18h18_16 (ChainAt.cons partL632k18h18_17 (ChainAt.cons partL632k18h18_18 (ChainAt.cons partL632k18h18_19 (ChainAt.cons partL632k18h18_20 (ChainAt.cons partL632k18h18_21 (chainL632k18h18_22)))))))) (ChainAt.cons partL632k18h18_73 (ChainAt.cons partL632k18h18_74 (ChainAt.cons partL632k18h18_75 (ChainAt.cons partL632k18h18_76 (ChainAt.cons partL632k18h18_77 (ChainAt.cons partL632k18h18_78 (ChainAt.cons partL632k18h18_79 (ChainAt.cons partL632k18h18_80 (ChainAt.cons partL632k18h18_81 (ChainAt.cons partL632k18h18_82 (chainL632k18h18_83)))))))))))

private theorem chainL632k18h18_13 : ChainAt false policyL632k18h18 18 18 95775 0 1000000 :=
  ChainAt.cons partL632k18h18_13 (chainL632k18h18_14)

private theorem coverL632k18h18 : Covers false policyL632k18h18 18 18 :=
  ChainAt.cons partL632k18h18_0 (ChainAt.cons partL632k18h18_1 (ChainAt.cons partL632k18h18_2 (ChainAt.cons partL632k18h18_3 (ChainAt.cons partL632k18h18_4 (ChainAt.cons partL632k18h18_5 (ChainAt.cons partL632k18h18_6 (ChainAt.cons partL632k18h18_7 (ChainAt.cons partL632k18h18_8 (ChainAt.cons partL632k18h18_9 (ChainAt.cons partL632k18h18_10 (ChainAt.cons partL632k18h18_11 (ChainAt.cons partL632k18h18_12 (chainL632k18h18_13)))))))))))))

theorem rangeL632k18h18 : Section 632 639 18 18 :=
  section_of (p:=9967) (u:=102350) (P:=43241) coverL632k18h18 tollL632k18h18 gainL632k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
