module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 617, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k18h18 : Mid.Policy := ⟨604, 617, 8, 5, 10029, 102684, false⟩

private theorem gainL604k18h18 : WorstPoint.Gram.checkGain true 17 42627 604 14 = true := by
  decide +kernel

private theorem tollL604k18h18 : WorstPoint.crestToll policyL604k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k18h18_0 : entry false policyL604k18h18 18 18 254000 162298 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_1 : entry false policyL604k18h18 18 18 162298 144196 4 1614961 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_2 : entry false policyL604k18h18 18 18 144196 135384 4 1522437 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_3 : entry false policyL604k18h18 18 18 135384 130908 4 1475295 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_4 : entry false policyL604k18h18 18 18 130908 128672 4 1450761 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_5 : entry false policyL604k18h18 18 18 128672 127468 4 1438347 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_6 : entry false policyL604k18h18 18 18 127468 126871 4 1431619 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_7 : entry false policyL604k18h18 18 18 126871 126596 4 1428271 0 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_9 : entry false policyL604k18h18 18 18 126596 117726 4 1426725 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_10 : entry false policyL604k18h18 18 18 117726 108835 4 1375961 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_11 : entry false policyL604k18h18 18 18 108835 103616 5 1323119 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_12 : entry false policyL604k18h18 18 18 103616 100622 5 1291089 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_13 : entry false policyL604k18h18 18 18 100622 98666 5 1272351 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_14 : entry false policyL604k18h18 18 18 98666 97550 5 1259957 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_15 : entry false policyL604k18h18 18 18 97550 96992 5 1252831 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_16 : entry false policyL604k18h18 18 18 96992 96608 5 1249253 0 148711 = true := by
  decide +kernel

private theorem partL604k18h18_18 : entry false policyL604k18h18 18 18 96608 92085 5 1246785 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_19 : entry false policyL604k18h18 18 18 92085 89291 5 1217333 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_20 : entry false policyL604k18h18 18 18 89291 87624 5 1198775 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_21 : entry false policyL604k18h18 18 18 87624 86533 5 1187567 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_22 : entry false policyL604k18h18 18 18 86533 85874 5 1180171 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_23 : entry false policyL604k18h18 18 18 85874 85527 5 1175683 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_24 : entry false policyL604k18h18 18 18 85527 85301 5 1173311 0 74355 = true := by
  decide +kernel

private theorem partL604k18h18_26 : entry false policyL604k18h18 18 18 85301 81380 4 721303893066 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_27 : entry false policyL604k18h18 18 18 81380 75978 4 737495882092 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_28 : entry false policyL604k18h18 18 18 75978 68618 4 760027866102 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_29 : entry false policyL604k18h18 18 18 68618 58563 4 791163842474 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_30 : entry false policyL604k18h18 18 18 58563 44871 4 834555806056 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_31 : entry false policyL604k18h18 18 18 44871 25889 4 895351746172 0 37177 = true := by
  decide +kernel

private theorem partL604k18h18_32 : entry false policyL604k18h18 18 18 25889 0 3 647114 0 37177 = true := by
  decide +kernel

private theorem chainL604k18h18_27 : ChainAt false policyL604k18h18 18 18 81380 0 37177 :=
  ChainAt.cons partL604k18h18_27 (ChainAt.cons partL604k18h18_28 (ChainAt.cons partL604k18h18_29 (ChainAt.cons partL604k18h18_30 (ChainAt.cons partL604k18h18_31 (ChainAt.endAt partL604k18h18_32)))))

private theorem partL604k18h18_33 : entry false policyL604k18h18 18 18 85301 83253 5 1113689 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_34 : entry false policyL604k18h18 18 18 83253 81957 5 1097749 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_35 : entry false policyL604k18h18 18 18 81957 80765 4 594437681966 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_36 : entry false policyL604k18h18 18 18 80765 79167 4 599275677316 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_37 : entry false policyL604k18h18 18 18 79167 77017 4 605781670956 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_38 : entry false policyL604k18h18 18 18 77017 74231 4 614569662168 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_39 : entry false policyL604k18h18 18 18 74231 70534 4 626015650350 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_40 : entry false policyL604k18h18 18 18 70534 65608 4 641309633862 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_41 : entry false policyL604k18h18 18 18 65608 59011 4 661877610282 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_42 : entry false policyL604k18h18 18 18 59011 50233 4 689775575282 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_43 : entry false policyL604k18h18 18 18 50233 37877 4 793296 37177 74355 = true := by
  decide +kernel

private theorem partL604k18h18_44 : entry false policyL604k18h18 18 18 37877 17193 4 638350 37177 74355 = true := by
  decide +kernel

private theorem chainL604k18h18_45 : ChainAt false policyL604k18h18 18 18 17193 37177 74355 :=
  ChainAt.close (by decide +kernel : min 74355 (Maple.exteriorCost 17193) < 37177)

private theorem chainL604k18h18_34 : ChainAt false policyL604k18h18 18 18 83253 37177 74355 :=
  ChainAt.cons partL604k18h18_34 (ChainAt.cons partL604k18h18_35 (ChainAt.cons partL604k18h18_36 (ChainAt.cons partL604k18h18_37 (ChainAt.cons partL604k18h18_38 (ChainAt.cons partL604k18h18_39 (ChainAt.cons partL604k18h18_40 (ChainAt.cons partL604k18h18_41 (ChainAt.cons partL604k18h18_42 (ChainAt.cons partL604k18h18_43 (ChainAt.cons partL604k18h18_44 (chainL604k18h18_45)))))))))))

private theorem chainL604k18h18_25 : ChainAt false policyL604k18h18 18 18 85301 0 74355 :=
  ChainAt.split (mid:=37177) (ChainAt.cons partL604k18h18_26 (chainL604k18h18_27)) (ChainAt.cons partL604k18h18_33 (chainL604k18h18_34))

private theorem partL604k18h18_46 : entry false policyL604k18h18 18 18 96608 93267 5 1138631 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_47 : entry false policyL604k18h18 18 18 93267 90954 5 1111151 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_48 : entry false policyL604k18h18 18 18 90954 89304 5 1091657 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_49 : entry false policyL604k18h18 18 18 89304 88308 5 1077499 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_50 : entry false policyL604k18h18 18 18 88308 87480 5 1068847 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_51 : entry false policyL604k18h18 18 18 87480 86973 5 1061593 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_52 : entry false policyL604k18h18 18 18 86973 86580 5 1057121 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_53 : entry false policyL604k18h18 18 18 86580 86341 5 1053641 74355 148711 = true := by
  decide +kernel

private theorem partL604k18h18_55 : entry false policyL604k18h18 18 18 86341 84023 5 1051517 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_56 : entry false policyL604k18h18 18 18 84023 82496 5 1030653 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_57 : entry false policyL604k18h18 18 18 82496 81449 5 1016635 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_58 : entry false policyL604k18h18 18 18 81449 80766 5 1006891 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_59 : entry false policyL604k18h18 18 18 80766 80164 5 1000473 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_60 : entry false policyL604k18h18 18 18 80164 79755 5 994777 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_61 : entry false policyL604k18h18 18 18 79755 79446 5 990885 74355 111533 = true := by
  decide +kernel

private theorem partL604k18h18_63 : entry false policyL604k18h18 18 18 79446 76952 4 466153454082 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_64 : entry false policyL604k18h18 18 18 76952 73558 4 476143439848 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_65 : entry false policyL604k18h18 18 18 73558 68892 4 489819419344 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_66 : entry false policyL604k18h18 18 18 68892 62511 4 508777388696 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_67 : entry false policyL604k18h18 18 18 62511 53678 4 535001341018 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_68 : entry false policyL604k18h18 18 18 53678 41152 4 571903259028 74355 92944 = true := by
  decide +kernel

private theorem partL604k18h18_69 : entry false policyL604k18h18 18 18 41152 19365 5 444978 74355 92944 = true := by
  decide +kernel

private theorem chainL604k18h18_70 : ChainAt false policyL604k18h18 18 18 19365 74355 92944 :=
  ChainAt.close (by decide +kernel : min 92944 (Maple.exteriorCost 19365) < 74355)

private theorem chainL604k18h18_69 : ChainAt false policyL604k18h18 18 18 41152 74355 92944 :=
  ChainAt.cons partL604k18h18_69 (chainL604k18h18_70)

private theorem partL604k18h18_71 : entry false policyL604k18h18 18 18 79446 77406 5 939159 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_72 : entry false policyL604k18h18 18 18 77406 75895 4 405857322922 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_73 : entry false policyL604k18h18 18 18 75895 73787 4 411871312130 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_74 : entry false policyL604k18h18 18 18 73787 70888 4 420291296416 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_75 : entry false policyL604k18h18 18 18 70888 66907 4 431931273410 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_76 : entry false policyL604k18h18 18 18 66907 61325 4 448025238684 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_77 : entry false policyL604k18h18 18 18 61325 53412 4 470815181944 92944 111533 = true := by
  decide +kernel

private theorem partL604k18h18_78 : entry false policyL604k18h18 18 18 53412 41096 5 570968 92944 111533 = true := by
  decide +kernel

private theorem chainL604k18h18_79 : ChainAt false policyL604k18h18 18 18 41096 92944 111533 :=
  ChainAt.close (by decide +kernel : min 111533 (Maple.exteriorCost 41096) < 92944)

private theorem chainL604k18h18_77 : ChainAt false policyL604k18h18 18 18 61325 92944 111533 :=
  ChainAt.cons partL604k18h18_77 (ChainAt.cons partL604k18h18_78 (chainL604k18h18_79))

private theorem chainL604k18h18_62 : ChainAt false policyL604k18h18 18 18 79446 74355 111533 :=
  ChainAt.split (mid:=92944) (ChainAt.cons partL604k18h18_63 (ChainAt.cons partL604k18h18_64 (ChainAt.cons partL604k18h18_65 (ChainAt.cons partL604k18h18_66 (ChainAt.cons partL604k18h18_67 (ChainAt.cons partL604k18h18_68 (chainL604k18h18_69))))))) (ChainAt.cons partL604k18h18_71 (ChainAt.cons partL604k18h18_72 (ChainAt.cons partL604k18h18_73 (ChainAt.cons partL604k18h18_74 (ChainAt.cons partL604k18h18_75 (ChainAt.cons partL604k18h18_76 (chainL604k18h18_77)))))))

private theorem chainL604k18h18_55 : ChainAt false policyL604k18h18 18 18 86341 74355 111533 :=
  ChainAt.cons partL604k18h18_55 (ChainAt.cons partL604k18h18_56 (ChainAt.cons partL604k18h18_57 (ChainAt.cons partL604k18h18_58 (ChainAt.cons partL604k18h18_59 (ChainAt.cons partL604k18h18_60 (ChainAt.cons partL604k18h18_61 (chainL604k18h18_62)))))))

private theorem partL604k18h18_80 : entry false policyL604k18h18 18 18 86341 83120 5 960711 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_81 : entry false policyL604k18h18 18 18 83120 80793 5 924729 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_82 : entry false policyL604k18h18 18 18 80793 78777 5 897535 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_83 : entry false policyL604k18h18 18 18 78777 77226 5 873051 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_84 : entry false policyL604k18h18 18 18 77226 75989 5 853563 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_85 : entry false policyL604k18h18 18 18 75989 74986 5 837575 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_86 : entry false policyL604k18h18 18 18 74986 74223 5 824299 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_87 : entry false policyL604k18h18 18 18 74223 73596 5 813999 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_88 : entry false policyL604k18h18 18 18 73596 72933 5 805397 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_89 : entry false policyL604k18h18 18 18 72933 72325 5 796159 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_90 : entry false policyL604k18h18 18 18 72325 71811 5 787555 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_91 : entry false policyL604k18h18 18 18 71811 71395 5 780175 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_92 : entry false policyL604k18h18 18 18 71395 71024 5 774131 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_93 : entry false policyL604k18h18 18 18 71024 70726 5 768683 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_94 : entry false policyL604k18h18 18 18 70726 70454 5 764267 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_95 : entry false policyL604k18h18 18 18 70454 70221 5 760205 111533 148711 = true := by
  decide +kernel

private theorem partL604k18h18_97 : entry false policyL604k18h18 18 18 70221 67018 5 326775083474 111533 130122 = true := by
  decide +kernel

private theorem partL604k18h18_98 : entry false policyL604k18h18 18 18 67018 62152 5 339359045292 111533 130122 = true := by
  decide +kernel

private theorem partL604k18h18_99 : entry false policyL604k18h18 18 18 62152 54525 5 358628974982 111533 130122 = true := by
  decide +kernel

private theorem partL604k18h18_100 : entry false policyL604k18h18 18 18 54525 36481 5 389208788686 111533 130122 = true := by
  decide +kernel

private theorem chainL604k18h18_101 : ChainAt false policyL604k18h18 18 18 36481 111533 130122 :=
  ChainAt.close (by decide +kernel : min 130122 (Maple.exteriorCost 36481) < 111533)

private theorem partL604k18h18_102 : entry false policyL604k18h18 18 18 70221 65895 5 651425 130122 148711 = true := by
  decide +kernel

private theorem partL604k18h18_103 : entry false policyL604k18h18 18 18 65895 57100 5 276366824850 130122 148711 = true := by
  decide +kernel

private theorem chainL604k18h18_104 : ChainAt false policyL604k18h18 18 18 57100 130122 148711 :=
  ChainAt.close (by decide +kernel : min 148711 (Maple.exteriorCost 57100) < 130122)

private theorem chainL604k18h18_96 : ChainAt false policyL604k18h18 18 18 70221 111533 148711 :=
  ChainAt.split (mid:=130122) (ChainAt.cons partL604k18h18_97 (ChainAt.cons partL604k18h18_98 (ChainAt.cons partL604k18h18_99 (ChainAt.cons partL604k18h18_100 (chainL604k18h18_101))))) (ChainAt.cons partL604k18h18_102 (ChainAt.cons partL604k18h18_103 (chainL604k18h18_104)))

private theorem chainL604k18h18_94 : ChainAt false policyL604k18h18 18 18 70726 111533 148711 :=
  ChainAt.cons partL604k18h18_94 (ChainAt.cons partL604k18h18_95 (chainL604k18h18_96))

private theorem chainL604k18h18_80 : ChainAt false policyL604k18h18 18 18 86341 111533 148711 :=
  ChainAt.cons partL604k18h18_80 (ChainAt.cons partL604k18h18_81 (ChainAt.cons partL604k18h18_82 (ChainAt.cons partL604k18h18_83 (ChainAt.cons partL604k18h18_84 (ChainAt.cons partL604k18h18_85 (ChainAt.cons partL604k18h18_86 (ChainAt.cons partL604k18h18_87 (ChainAt.cons partL604k18h18_88 (ChainAt.cons partL604k18h18_89 (ChainAt.cons partL604k18h18_90 (ChainAt.cons partL604k18h18_91 (ChainAt.cons partL604k18h18_92 (ChainAt.cons partL604k18h18_93 (chainL604k18h18_94))))))))))))))

private theorem chainL604k18h18_54 : ChainAt false policyL604k18h18 18 18 86341 74355 148711 :=
  ChainAt.split (mid:=111533) (chainL604k18h18_55) (chainL604k18h18_80)

private theorem chainL604k18h18_17 : ChainAt false policyL604k18h18 18 18 96608 0 148711 :=
  ChainAt.split (mid:=74355) (ChainAt.cons partL604k18h18_18 (ChainAt.cons partL604k18h18_19 (ChainAt.cons partL604k18h18_20 (ChainAt.cons partL604k18h18_21 (ChainAt.cons partL604k18h18_22 (ChainAt.cons partL604k18h18_23 (ChainAt.cons partL604k18h18_24 (chainL604k18h18_25)))))))) (ChainAt.cons partL604k18h18_46 (ChainAt.cons partL604k18h18_47 (ChainAt.cons partL604k18h18_48 (ChainAt.cons partL604k18h18_49 (ChainAt.cons partL604k18h18_50 (ChainAt.cons partL604k18h18_51 (ChainAt.cons partL604k18h18_52 (ChainAt.cons partL604k18h18_53 (chainL604k18h18_54)))))))))

private theorem chainL604k18h18_13 : ChainAt false policyL604k18h18 18 18 100622 0 148711 :=
  ChainAt.cons partL604k18h18_13 (ChainAt.cons partL604k18h18_14 (ChainAt.cons partL604k18h18_15 (ChainAt.cons partL604k18h18_16 (chainL604k18h18_17))))

private theorem partL604k18h18_105 : entry false policyL604k18h18 18 18 126596 115969 4 1262343 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_106 : entry false policyL604k18h18 18 18 115969 108693 5 1169425 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_107 : entry false policyL604k18h18 18 18 108693 102163 5 1099595 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_108 : entry false policyL604k18h18 18 18 102163 96154 5 1031263 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_109 : entry false policyL604k18h18 18 18 96154 90766 5 962173 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_110 : entry false policyL604k18h18 18 18 90766 85340 5 893411 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_111 : entry false policyL604k18h18 18 18 85340 79553 5 814949 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_112 : entry false policyL604k18h18 18 18 79553 72732 5 715205 148711 1000000 = true := by
  decide +kernel

private theorem partL604k18h18_113 : entry false policyL604k18h18 18 18 72732 62933 5 550901 148711 1000000 = true := by
  decide +kernel

private theorem chainL604k18h18_114 : ChainAt false policyL604k18h18 18 18 62933 148711 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62933) < 148711)

private theorem chainL604k18h18_109 : ChainAt false policyL604k18h18 18 18 96154 148711 1000000 :=
  ChainAt.cons partL604k18h18_109 (ChainAt.cons partL604k18h18_110 (ChainAt.cons partL604k18h18_111 (ChainAt.cons partL604k18h18_112 (ChainAt.cons partL604k18h18_113 (chainL604k18h18_114)))))

private theorem chainL604k18h18_8 : ChainAt false policyL604k18h18 18 18 126596 0 1000000 :=
  ChainAt.split (mid:=148711) (ChainAt.cons partL604k18h18_9 (ChainAt.cons partL604k18h18_10 (ChainAt.cons partL604k18h18_11 (ChainAt.cons partL604k18h18_12 (chainL604k18h18_13))))) (ChainAt.cons partL604k18h18_105 (ChainAt.cons partL604k18h18_106 (ChainAt.cons partL604k18h18_107 (ChainAt.cons partL604k18h18_108 (chainL604k18h18_109)))))

private theorem coverL604k18h18 : Covers false policyL604k18h18 18 18 :=
  ChainAt.cons partL604k18h18_0 (ChainAt.cons partL604k18h18_1 (ChainAt.cons partL604k18h18_2 (ChainAt.cons partL604k18h18_3 (ChainAt.cons partL604k18h18_4 (ChainAt.cons partL604k18h18_5 (ChainAt.cons partL604k18h18_6 (ChainAt.cons partL604k18h18_7 (chainL604k18h18_8))))))))

theorem rangeL604k18h18 : Section 604 617 18 18 :=
  section_of (p:=10029) (u:=102684) (P:=42627) coverL604k18h18 tollL604k18h18 gainL604k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
