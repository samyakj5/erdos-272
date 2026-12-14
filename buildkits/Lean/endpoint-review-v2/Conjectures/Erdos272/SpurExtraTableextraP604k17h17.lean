module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP604k17h17 : Mid.Policy := ⟨604, 631, 29, 17, 10027, 97961, false⟩

private theorem gainextraP604k17h17 : WorstPoint.Gram.checkGain false 17 35390 604 28 = true := by
  decide +kernel

private theorem tollextraP604k17h17 : WorstPoint.crestToll policyextraP604k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP604k17h17_0 : entry false policyextraP604k17h17 17 17 254000 165079 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_1 : entry false policyextraP604k17h17 17 17 165079 140063 4 1629199 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_2 : entry false policyextraP604k17h17 17 17 140063 126531 4 1501001 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_3 : entry false policyextraP604k17h17 17 17 126531 119193 4 1426849 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_4 : entry false policyextraP604k17h17 17 17 119193 106820 4 1384975 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_5 : entry false policyextraP604k17h17 17 17 106820 97153 4 1311335 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_6 : entry false policyextraP604k17h17 17 17 97153 90646 4 1250777 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_7 : entry false policyextraP604k17h17 17 17 90646 86422 4 1208301 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_8 : entry false policyextraP604k17h17 17 17 86422 83647 4 1179907 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_9 : entry false policyextraP604k17h17 17 17 83647 81763 4 1160873 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_10 : entry false policyextraP604k17h17 17 17 81763 80645 4 1147771 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_11 : entry false policyextraP604k17h17 17 17 80645 79908 4 1139925 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_12 : entry false policyextraP604k17h17 17 17 79908 79453 4 1134723 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_13 : entry false policyextraP604k17h17 17 17 79453 79094 4 1131499 0 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_15 : entry false policyextraP604k17h17 17 17 79094 74044 4 1128949 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_16 : entry false policyextraP604k17h17 17 17 74044 71537 4 1092443 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_17 : entry false policyextraP604k17h17 17 17 71537 70146 5 1073859 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_18 : entry false policyextraP604k17h17 17 17 70146 69055 5 1063405 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_19 : entry false policyextraP604k17h17 17 17 69055 68349 5 1055135 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_20 : entry false policyextraP604k17h17 17 17 68349 67918 5 1049747 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_21 : entry false policyextraP604k17h17 17 17 67918 67687 5 1046445 0 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_23 : entry false policyextraP604k17h17 17 17 67687 64670 5 1044671 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_24 : entry false policyextraP604k17h17 17 17 64670 62690 5 1021213 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_25 : entry false policyextraP604k17h17 17 17 62690 61336 5 1005521 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_26 : entry false policyextraP604k17h17 17 17 61336 60469 5 994647 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_27 : entry false policyextraP604k17h17 17 17 60469 59930 5 987619 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_28 : entry false policyextraP604k17h17 17 17 59930 59537 5 983227 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_29 : entry false policyextraP604k17h17 17 17 59537 59205 5 980011 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_30 : entry false policyextraP604k17h17 17 17 59205 58941 5 977285 0 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_32 : entry false policyextraP604k17h17 17 17 58941 56957 4 832939808050 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_33 : entry false policyextraP604k17h17 17 17 56957 53897 4 841615800242 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_34 : entry false policyextraP604k17h17 17 17 53897 49102 4 855079787708 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_35 : entry false policyextraP604k17h17 17 17 49102 41565 4 876379766738 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_36 : entry false policyextraP604k17h17 17 17 41565 29620 4 910381729880 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_37 : entry false policyextraP604k17h17 17 17 29620 10379 4 965661658080 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_38 : entry false policyextraP604k17h17 17 17 10379 0 2 411510 0 21648 = true := by
  decide +kernel

private theorem partextraP604k17h17_39 : entry false policyextraP604k17h17 17 17 58941 57357 5 925789 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_40 : entry false policyextraP604k17h17 17 17 57357 56218 5 911243 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_41 : entry false policyextraP604k17h17 17 17 56218 54813 4 761197661826 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_42 : entry false policyextraP604k17h17 17 17 54813 52725 4 767289654644 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_43 : entry false policyextraP604k17h17 17 17 52725 49470 4 776381643610 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_44 : entry false policyextraP604k17h17 17 17 49470 44500 4 790647625478 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_45 : entry false policyextraP604k17h17 17 17 44500 36633 4 812647595260 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_46 : entry false policyextraP604k17h17 17 17 36633 24178 4 848031539392 21648 43296 = true := by
  decide +kernel

private theorem partextraP604k17h17_47 : entry false policyextraP604k17h17 17 17 24178 89 4 511558 21648 43296 = true := by
  decide +kernel

private theorem chainextraP604k17h17_48 : ChainAt false policyextraP604k17h17 17 17 89 21648 43296 :=
  ChainAt.close (by decide +kernel : min 43296 (Maple.exteriorCost 89) < 21648)

private theorem chainextraP604k17h17_31 : ChainAt false policyextraP604k17h17 17 17 58941 0 43296 :=
  ChainAt.split (mid:=21648) (ChainAt.cons partextraP604k17h17_32 (ChainAt.cons partextraP604k17h17_33 (ChainAt.cons partextraP604k17h17_34 (ChainAt.cons partextraP604k17h17_35 (ChainAt.cons partextraP604k17h17_36 (ChainAt.cons partextraP604k17h17_37 (ChainAt.endAt partextraP604k17h17_38))))))) (ChainAt.cons partextraP604k17h17_39 (ChainAt.cons partextraP604k17h17_40 (ChainAt.cons partextraP604k17h17_41 (ChainAt.cons partextraP604k17h17_42 (ChainAt.cons partextraP604k17h17_43 (ChainAt.cons partextraP604k17h17_44 (ChainAt.cons partextraP604k17h17_45 (ChainAt.cons partextraP604k17h17_46 (ChainAt.cons partextraP604k17h17_47 (chainextraP604k17h17_48))))))))))

private theorem chainextraP604k17h17_27 : ChainAt false policyextraP604k17h17 17 17 60469 0 43296 :=
  ChainAt.cons partextraP604k17h17_27 (ChainAt.cons partextraP604k17h17_28 (ChainAt.cons partextraP604k17h17_29 (ChainAt.cons partextraP604k17h17_30 (chainextraP604k17h17_31))))

private theorem partextraP604k17h17_49 : entry false policyextraP604k17h17 17 17 67687 64974 5 953219 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_50 : entry false policyextraP604k17h17 17 17 64974 63004 5 927681 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_51 : entry false policyextraP604k17h17 17 17 63004 61667 5 908637 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_52 : entry false policyextraP604k17h17 17 17 61667 60621 5 895455 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_53 : entry false policyextraP604k17h17 17 17 60621 59945 5 884991 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_54 : entry false policyextraP604k17h17 17 17 59945 59483 5 878153 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_55 : entry false policyextraP604k17h17 17 17 59483 59096 5 873447 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_56 : entry false policyextraP604k17h17 17 17 59096 58732 5 869481 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_57 : entry false policyextraP604k17h17 17 17 58732 58474 5 865735 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_58 : entry false policyextraP604k17h17 17 17 58474 58239 5 863067 43296 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_60 : entry false policyextraP604k17h17 17 17 58239 56590 5 860629 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_61 : entry false policyextraP604k17h17 17 17 56590 55417 5 843303 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_62 : entry false policyextraP604k17h17 17 17 55417 54563 5 830731 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_63 : entry false policyextraP604k17h17 17 17 54563 53927 5 821441 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_64 : entry false policyextraP604k17h17 17 17 53927 53316 4 688259502704 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_65 : entry false policyextraP604k17h17 17 17 53316 52355 4 690885498544 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_66 : entry false policyextraP604k17h17 17 17 52355 50870 4 695023491880 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_67 : entry false policyextraP604k17h17 17 17 50870 48605 4 701435481266 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_68 : entry false policyextraP604k17h17 17 17 48605 45123 4 711255464274 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_69 : entry false policyextraP604k17h17 17 17 45123 39608 4 726459436000 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_70 : entry false policyextraP604k17h17 17 17 39608 30339 4 633602 43296 64944 = true := by
  decide +kernel

private theorem partextraP604k17h17_71 : entry false policyextraP604k17h17 17 17 30339 11727 4 473416 43296 64944 = true := by
  decide +kernel

private theorem chainextraP604k17h17_72 : ChainAt false policyextraP604k17h17 17 17 11727 43296 64944 :=
  ChainAt.close (by decide +kernel : min 64944 (Maple.exteriorCost 11727) < 43296)

private theorem chainextraP604k17h17_67 : ChainAt false policyextraP604k17h17 17 17 50870 43296 64944 :=
  ChainAt.cons partextraP604k17h17_67 (ChainAt.cons partextraP604k17h17_68 (ChainAt.cons partextraP604k17h17_69 (ChainAt.cons partextraP604k17h17_70 (ChainAt.cons partextraP604k17h17_71 (chainextraP604k17h17_72)))))

private theorem partextraP604k17h17_73 : entry false policyextraP604k17h17 17 17 58239 55836 5 788979 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_74 : entry false policyextraP604k17h17 17 17 55836 53961 5 758945 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_75 : entry false policyextraP604k17h17 17 17 53961 52460 5 734469 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_76 : entry false policyextraP604k17h17 17 17 52460 51161 5 714131 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_77 : entry false policyextraP604k17h17 17 17 51161 50012 5 695935 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_78 : entry false policyextraP604k17h17 17 17 50012 48790 4 622933302266 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_79 : entry false policyextraP604k17h17 17 17 48790 46856 4 628167289274 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_80 : entry false policyextraP604k17h17 17 17 46856 43366 4 630894 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_81 : entry false policyextraP604k17h17 17 17 43366 36643 4 571124 64944 86592 = true := by
  decide +kernel

private theorem partextraP604k17h17_82 : entry false policyextraP604k17h17 17 17 36643 22291 4 423038 64944 86592 = true := by
  decide +kernel

private theorem chainextraP604k17h17_83 : ChainAt false policyextraP604k17h17 17 17 22291 64944 86592 :=
  ChainAt.close (by decide +kernel : min 86592 (Maple.exteriorCost 22291) < 64944)

private theorem chainextraP604k17h17_80 : ChainAt false policyextraP604k17h17 17 17 46856 64944 86592 :=
  ChainAt.cons partextraP604k17h17_80 (ChainAt.cons partextraP604k17h17_81 (ChainAt.cons partextraP604k17h17_82 (chainextraP604k17h17_83)))

private theorem chainextraP604k17h17_59 : ChainAt false policyextraP604k17h17 17 17 58239 43296 86592 :=
  ChainAt.split (mid:=64944) (ChainAt.cons partextraP604k17h17_60 (ChainAt.cons partextraP604k17h17_61 (ChainAt.cons partextraP604k17h17_62 (ChainAt.cons partextraP604k17h17_63 (ChainAt.cons partextraP604k17h17_64 (ChainAt.cons partextraP604k17h17_65 (ChainAt.cons partextraP604k17h17_66 (chainextraP604k17h17_67)))))))) (ChainAt.cons partextraP604k17h17_73 (ChainAt.cons partextraP604k17h17_74 (ChainAt.cons partextraP604k17h17_75 (ChainAt.cons partextraP604k17h17_76 (ChainAt.cons partextraP604k17h17_77 (ChainAt.cons partextraP604k17h17_78 (ChainAt.cons partextraP604k17h17_79 (chainextraP604k17h17_80))))))))

private theorem chainextraP604k17h17_53 : ChainAt false policyextraP604k17h17 17 17 60621 43296 86592 :=
  ChainAt.cons partextraP604k17h17_53 (ChainAt.cons partextraP604k17h17_54 (ChainAt.cons partextraP604k17h17_55 (ChainAt.cons partextraP604k17h17_56 (ChainAt.cons partextraP604k17h17_57 (ChainAt.cons partextraP604k17h17_58 (chainextraP604k17h17_59))))))

private theorem chainextraP604k17h17_22 : ChainAt false policyextraP604k17h17 17 17 67687 0 86592 :=
  ChainAt.split (mid:=43296) (ChainAt.cons partextraP604k17h17_23 (ChainAt.cons partextraP604k17h17_24 (ChainAt.cons partextraP604k17h17_25 (ChainAt.cons partextraP604k17h17_26 (chainextraP604k17h17_27))))) (ChainAt.cons partextraP604k17h17_49 (ChainAt.cons partextraP604k17h17_50 (ChainAt.cons partextraP604k17h17_51 (ChainAt.cons partextraP604k17h17_52 (chainextraP604k17h17_53)))))

private theorem partextraP604k17h17_84 : entry false policyextraP604k17h17 17 17 79094 75306 4 953563 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_85 : entry false policyextraP604k17h17 17 17 75306 71925 5 913497 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_86 : entry false policyextraP604k17h17 17 17 71925 68798 5 875797 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_87 : entry false policyextraP604k17h17 17 17 68798 65802 5 839021 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_88 : entry false policyextraP604k17h17 17 17 65802 62932 5 801757 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_89 : entry false policyextraP604k17h17 17 17 62932 60107 5 763845 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_90 : entry false policyextraP604k17h17 17 17 60107 57348 5 723967 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_91 : entry false policyextraP604k17h17 17 17 57348 54309 5 681987 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_92 : entry false policyextraP604k17h17 17 17 54309 51130 5 631279 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_93 : entry false policyextraP604k17h17 17 17 51130 47348 5 571313 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_94 : entry false policyextraP604k17h17 17 17 47348 41917 4 485122 86592 1000000 = true := by
  decide +kernel

private theorem partextraP604k17h17_95 : entry false policyextraP604k17h17 17 17 41917 27067 4 576088842316 86592 1000000 = true := by
  decide +kernel

private theorem chainextraP604k17h17_96 : ChainAt false policyextraP604k17h17 17 17 27067 86592 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 27067) < 86592)

private theorem chainextraP604k17h17_14 : ChainAt false policyextraP604k17h17 17 17 79094 0 1000000 :=
  ChainAt.split (mid:=86592) (ChainAt.cons partextraP604k17h17_15 (ChainAt.cons partextraP604k17h17_16 (ChainAt.cons partextraP604k17h17_17 (ChainAt.cons partextraP604k17h17_18 (ChainAt.cons partextraP604k17h17_19 (ChainAt.cons partextraP604k17h17_20 (ChainAt.cons partextraP604k17h17_21 (chainextraP604k17h17_22)))))))) (ChainAt.cons partextraP604k17h17_84 (ChainAt.cons partextraP604k17h17_85 (ChainAt.cons partextraP604k17h17_86 (ChainAt.cons partextraP604k17h17_87 (ChainAt.cons partextraP604k17h17_88 (ChainAt.cons partextraP604k17h17_89 (ChainAt.cons partextraP604k17h17_90 (ChainAt.cons partextraP604k17h17_91 (ChainAt.cons partextraP604k17h17_92 (ChainAt.cons partextraP604k17h17_93 (ChainAt.cons partextraP604k17h17_94 (ChainAt.cons partextraP604k17h17_95 (chainextraP604k17h17_96)))))))))))))

private theorem chainextraP604k17h17_13 : ChainAt false policyextraP604k17h17 17 17 79453 0 1000000 :=
  ChainAt.cons partextraP604k17h17_13 (chainextraP604k17h17_14)

private theorem coverextraP604k17h17 : Covers false policyextraP604k17h17 17 17 :=
  ChainAt.cons partextraP604k17h17_0 (ChainAt.cons partextraP604k17h17_1 (ChainAt.cons partextraP604k17h17_2 (ChainAt.cons partextraP604k17h17_3 (ChainAt.cons partextraP604k17h17_4 (ChainAt.cons partextraP604k17h17_5 (ChainAt.cons partextraP604k17h17_6 (ChainAt.cons partextraP604k17h17_7 (ChainAt.cons partextraP604k17h17_8 (ChainAt.cons partextraP604k17h17_9 (ChainAt.cons partextraP604k17h17_10 (ChainAt.cons partextraP604k17h17_11 (ChainAt.cons partextraP604k17h17_12 (chainextraP604k17h17_13)))))))))))))

theorem rangeextraP604k17h17 : Section false 604 631 17 17 :=
  section_of (k:=17) (H:=17) (N:=604) (M:=631) (p:=10027) (u:=97961) (P:=35390) coverextraP604k17h17 tollextraP604k17h17 gainextraP604k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
