module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 617, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k18h18 : Mid.Policy := ⟨604, 617, 8, 5, 10029, 99007, false⟩

private theorem gainP604k18h18 : WorstPoint.Gram.checkGain false 18 37302 604 14 = true := by
  decide +kernel

private theorem tollP604k18h18 : WorstPoint.crestToll policyP604k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k18h18_0 : entry false policyP604k18h18 18 18 254000 165975 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_1 : entry false policyP604k18h18 18 18 165975 142508 4 1633113 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_2 : entry false policyP604k18h18 18 18 142508 131037 4 1513521 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_3 : entry false policyP604k18h18 18 18 131037 125146 4 1451473 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_4 : entry false policyP604k18h18 18 18 125146 122178 4 1418551 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_5 : entry false policyP604k18h18 18 18 122178 115103 4 1401671 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_6 : entry false policyP604k18h18 18 18 115103 109547 4 1360585 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_7 : entry false policyP604k18h18 18 18 109547 105857 4 1327427 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_8 : entry false policyP604k18h18 18 18 105857 103593 4 1304939 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_9 : entry false policyP604k18h18 18 18 103593 102210 4 1290947 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_10 : entry false policyP604k18h18 18 18 102210 101100 4 1282323 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_11 : entry false policyP604k18h18 18 18 101100 100493 4 1275361 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_12 : entry false policyP604k18h18 18 18 100493 100146 4 1271537 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_13 : entry false policyP604k18h18 18 18 100146 99912 4 1269347 0 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_15 : entry false policyP604k18h18 18 18 99912 94015 5 1267867 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_16 : entry false policyP604k18h18 18 18 94015 90485 5 1229987 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_17 : entry false policyP604k18h18 18 18 90485 88263 5 1206741 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_18 : entry false policyP604k18h18 18 18 88263 86865 5 1191875 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_19 : entry false policyP604k18h18 18 18 86865 86040 5 1182427 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_20 : entry false policyP604k18h18 18 18 86040 85595 5 1176815 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_21 : entry false policyP604k18h18 18 18 85595 85306 5 1173777 0 112588 = true := by
  decide +kernel

private theorem partP604k18h18_23 : entry false policyP604k18h18 18 18 85306 81794 5 1171799 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_24 : entry false policyP604k18h18 18 18 81794 79618 5 1147499 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_25 : entry false policyP604k18h18 18 18 79618 78193 5 1132179 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_26 : entry false policyP604k18h18 18 18 78193 77351 5 1122033 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_27 : entry false policyP604k18h18 18 18 77351 76878 5 1115993 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_28 : entry false policyP604k18h18 18 18 76878 76598 5 1112587 0 56294 = true := by
  decide +kernel

private theorem partP604k18h18_30 : entry false policyP604k18h18 18 18 76598 70913 4 757427867990 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_31 : entry false policyP604k18h18 18 18 70913 62981 4 781399850088 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_32 : entry false policyP604k18h18 18 18 62981 51947 4 815363822714 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_33 : entry false policyP604k18h18 18 18 51947 36468 4 863675778860 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_34 : entry false policyP604k18h18 18 18 36468 14420 4 933717701090 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_35 : entry false policyP604k18h18 18 18 14420 0 2 483844 0 28147 = true := by
  decide +kernel

private theorem partP604k18h18_36 : entry false policyP604k18h18 18 18 76598 74029 4 650339711922 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_37 : entry false policyP604k18h18 18 18 74029 70567 4 660955701808 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_38 : entry false policyP604k18h18 18 18 70567 65854 4 675355687558 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_39 : entry false policyP604k18h18 18 18 65854 59446 4 695133666890 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_40 : entry false policyP604k18h18 18 18 59446 50721 4 722359636054 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_41 : entry false policyP604k18h18 18 18 50721 38772 4 760081587692 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_42 : entry false policyP604k18h18 18 18 38772 20845 4 690950 28147 56294 = true := by
  decide +kernel

private theorem partP604k18h18_43 : entry false policyP604k18h18 18 18 20845 0 3 393740 28147 56294 = true := by
  decide +kernel

private theorem chainP604k18h18_29 : ChainAt false policyP604k18h18 18 18 76598 0 56294 :=
  ChainAt.split (mid:=28147) (ChainAt.cons partP604k18h18_30 (ChainAt.cons partP604k18h18_31 (ChainAt.cons partP604k18h18_32 (ChainAt.cons partP604k18h18_33 (ChainAt.cons partP604k18h18_34 (ChainAt.endAt partP604k18h18_35)))))) (ChainAt.cons partP604k18h18_36 (ChainAt.cons partP604k18h18_37 (ChainAt.cons partP604k18h18_38 (ChainAt.cons partP604k18h18_39 (ChainAt.cons partP604k18h18_40 (ChainAt.cons partP604k18h18_41 (ChainAt.cons partP604k18h18_42 (ChainAt.endAt partP604k18h18_43))))))))

private theorem chainP604k18h18_27 : ChainAt false policyP604k18h18 18 18 77351 0 56294 :=
  ChainAt.cons partP604k18h18_27 (ChainAt.cons partP604k18h18_28 (chainP604k18h18_29))

private theorem partP604k18h18_44 : entry false policyP604k18h18 18 18 85306 82441 5 1079023 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_45 : entry false policyP604k18h18 18 18 82441 80617 5 1054919 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_46 : entry false policyP604k18h18 18 18 80617 79247 5 1039245 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_47 : entry false policyP604k18h18 18 18 79247 78332 5 1027295 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_48 : entry false policyP604k18h18 18 18 78332 77764 5 1019225 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_49 : entry false policyP604k18h18 18 18 77764 77350 5 1014181 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_50 : entry false policyP604k18h18 18 18 77350 77092 5 1010485 56294 112588 = true := by
  decide +kernel

private theorem partP604k18h18_52 : entry false policyP604k18h18 18 18 77092 75112 5 1008175 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_53 : entry false policyP604k18h18 18 18 75112 73842 5 990237 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_54 : entry false policyP604k18h18 18 18 73842 72973 5 978537 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_55 : entry false policyP604k18h18 18 18 72973 72289 5 970437 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_56 : entry false policyP604k18h18 18 18 72289 71466 4 562221526228 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_57 : entry false policyP604k18h18 18 18 71466 70390 4 565593521798 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_58 : entry false policyP604k18h18 18 18 70390 68925 4 570011515906 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_59 : entry false policyP604k18h18 18 18 68925 67005 4 576041507690 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_60 : entry false policyP604k18h18 18 18 67005 64367 4 583971496564 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_61 : entry false policyP604k18h18 18 18 64367 60785 4 594923480564 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_62 : entry false policyP604k18h18 18 18 60785 55889 4 609893457348 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_63 : entry false policyP604k18h18 18 18 55889 49245 4 630549422330 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_64 : entry false policyP604k18h18 18 18 49245 39616 4 707914 56294 84441 = true := by
  decide +kernel

private theorem partP604k18h18_65 : entry false policyP604k18h18 18 18 39616 22864 4 559022 56294 84441 = true := by
  decide +kernel

private theorem chainP604k18h18_66 : ChainAt false policyP604k18h18 18 18 22864 56294 84441 :=
  ChainAt.close (by decide +kernel : min 84441 (Maple.exteriorCost 22864) < 56294)

private theorem chainP604k18h18_62 : ChainAt false policyP604k18h18 18 18 60785 56294 84441 :=
  ChainAt.cons partP604k18h18_62 (ChainAt.cons partP604k18h18_63 (ChainAt.cons partP604k18h18_64 (ChainAt.cons partP604k18h18_65 (chainP604k18h18_66))))

private theorem partP604k18h18_67 : entry false policyP604k18h18 18 18 77092 74587 5 938205 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_68 : entry false policyP604k18h18 18 18 74587 72804 5 911573 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_69 : entry false policyP604k18h18 18 18 72804 71340 5 892017 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_70 : entry false policyP604k18h18 18 18 71340 70258 5 875553 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_71 : entry false policyP604k18h18 18 18 70258 69492 5 863133 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_72 : entry false policyP604k18h18 18 18 69492 68950 5 854205 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_73 : entry false policyP604k18h18 18 18 68950 68579 5 847815 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_74 : entry false policyP604k18h18 18 18 68579 68284 5 843407 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_75 : entry false policyP604k18h18 18 18 68284 67966 5 839879 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_76 : entry false policyP604k18h18 18 18 67966 67730 5 836057 84441 112588 = true := by
  decide +kernel

private theorem partP604k18h18_78 : entry false policyP604k18h18 18 18 67730 64233 4 476103309308 84441 98514 = true := by
  decide +kernel

private theorem partP604k18h18_79 : entry false policyP604k18h18 18 18 64233 59313 4 490389279808 84441 98514 = true := by
  decide +kernel

private theorem partP604k18h18_80 : entry false policyP604k18h18 18 18 59313 52324 4 510669232608 84441 98514 = true := by
  decide +kernel

private theorem partP604k18h18_81 : entry false policyP604k18h18 18 18 52324 42078 4 539847148332 84441 98514 = true := by
  decide +kernel

private theorem partP604k18h18_82 : entry false policyP604k18h18 18 18 42078 20865 5 540758875142 84441 98514 = true := by
  decide +kernel

private theorem chainP604k18h18_83 : ChainAt false policyP604k18h18 18 18 20865 84441 98514 :=
  ChainAt.close (by decide +kernel : min 98514 (Maple.exteriorCost 20865) < 84441)

private theorem partP604k18h18_84 : entry false policyP604k18h18 18 18 67730 65302 4 424171202972 98514 112588 = true := by
  decide +kernel

private theorem partP604k18h18_85 : entry false policyP604k18h18 18 18 65302 61821 4 434007178180 98514 112588 = true := by
  decide +kernel

private theorem partP604k18h18_86 : entry false policyP604k18h18 18 18 61821 56847 4 448193138470 98514 112588 = true := by
  decide +kernel

private theorem partP604k18h18_87 : entry false policyP604k18h18 18 18 56847 48991 5 427625028488 98514 112588 = true := by
  decide +kernel

private theorem partP604k18h18_88 : entry false policyP604k18h18 18 18 48991 32183 5 459684846138 98514 112588 = true := by
  decide +kernel

private theorem chainP604k18h18_89 : ChainAt false policyP604k18h18 18 18 32183 98514 112588 :=
  ChainAt.close (by decide +kernel : min 112588 (Maple.exteriorCost 32183) < 98514)

private theorem chainP604k18h18_77 : ChainAt false policyP604k18h18 18 18 67730 84441 112588 :=
  ChainAt.split (mid:=98514) (ChainAt.cons partP604k18h18_78 (ChainAt.cons partP604k18h18_79 (ChainAt.cons partP604k18h18_80 (ChainAt.cons partP604k18h18_81 (ChainAt.cons partP604k18h18_82 (chainP604k18h18_83)))))) (ChainAt.cons partP604k18h18_84 (ChainAt.cons partP604k18h18_85 (ChainAt.cons partP604k18h18_86 (ChainAt.cons partP604k18h18_87 (ChainAt.cons partP604k18h18_88 (chainP604k18h18_89))))))

private theorem chainP604k18h18_51 : ChainAt false policyP604k18h18 18 18 77092 56294 112588 :=
  ChainAt.split (mid:=84441) (ChainAt.cons partP604k18h18_52 (ChainAt.cons partP604k18h18_53 (ChainAt.cons partP604k18h18_54 (ChainAt.cons partP604k18h18_55 (ChainAt.cons partP604k18h18_56 (ChainAt.cons partP604k18h18_57 (ChainAt.cons partP604k18h18_58 (ChainAt.cons partP604k18h18_59 (ChainAt.cons partP604k18h18_60 (ChainAt.cons partP604k18h18_61 (chainP604k18h18_62))))))))))) (ChainAt.cons partP604k18h18_67 (ChainAt.cons partP604k18h18_68 (ChainAt.cons partP604k18h18_69 (ChainAt.cons partP604k18h18_70 (ChainAt.cons partP604k18h18_71 (ChainAt.cons partP604k18h18_72 (ChainAt.cons partP604k18h18_73 (ChainAt.cons partP604k18h18_74 (ChainAt.cons partP604k18h18_75 (ChainAt.cons partP604k18h18_76 (chainP604k18h18_77)))))))))))

private theorem chainP604k18h18_48 : ChainAt false policyP604k18h18 18 18 78332 56294 112588 :=
  ChainAt.cons partP604k18h18_48 (ChainAt.cons partP604k18h18_49 (ChainAt.cons partP604k18h18_50 (chainP604k18h18_51)))

private theorem chainP604k18h18_22 : ChainAt false policyP604k18h18 18 18 85306 0 112588 :=
  ChainAt.split (mid:=56294) (ChainAt.cons partP604k18h18_23 (ChainAt.cons partP604k18h18_24 (ChainAt.cons partP604k18h18_25 (ChainAt.cons partP604k18h18_26 (chainP604k18h18_27))))) (ChainAt.cons partP604k18h18_44 (ChainAt.cons partP604k18h18_45 (ChainAt.cons partP604k18h18_46 (ChainAt.cons partP604k18h18_47 (chainP604k18h18_48)))))

private theorem partP604k18h18_90 : entry false policyP604k18h18 18 18 99912 95048 5 1093901 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_91 : entry false policyP604k18h18 18 18 95048 90923 5 1047693 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_92 : entry false policyP604k18h18 18 18 90923 87321 5 1006357 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_93 : entry false policyP604k18h18 18 18 87321 84136 5 968375 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_94 : entry false policyP604k18h18 18 18 84136 81285 5 933085 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_95 : entry false policyP604k18h18 18 18 81285 78757 5 899925 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_96 : entry false policyP604k18h18 18 18 78757 76214 5 869089 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_97 : entry false policyP604k18h18 18 18 76214 73818 5 836491 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_98 : entry false policyP604k18h18 18 18 73818 71582 5 804091 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_99 : entry false policyP604k18h18 18 18 71582 69220 5 772115 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_100 : entry false policyP604k18h18 18 18 69220 66861 5 736153 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_101 : entry false policyP604k18h18 18 18 66861 64256 5 697491 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_102 : entry false policyP604k18h18 18 18 64256 61393 5 650703 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_103 : entry false policyP604k18h18 18 18 61393 56993 5 357802950204 112588 1000000 = true := by
  decide +kernel

private theorem partP604k18h18_104 : entry false policyP604k18h18 18 18 56993 46270 5 375404852864 112588 1000000 = true := by
  decide +kernel

private theorem chainP604k18h18_105 : ChainAt false policyP604k18h18 18 18 46270 112588 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46270) < 112588)

private theorem chainP604k18h18_102 : ChainAt false policyP604k18h18 18 18 64256 112588 1000000 :=
  ChainAt.cons partP604k18h18_102 (ChainAt.cons partP604k18h18_103 (ChainAt.cons partP604k18h18_104 (chainP604k18h18_105)))

private theorem chainP604k18h18_14 : ChainAt false policyP604k18h18 18 18 99912 0 1000000 :=
  ChainAt.split (mid:=112588) (ChainAt.cons partP604k18h18_15 (ChainAt.cons partP604k18h18_16 (ChainAt.cons partP604k18h18_17 (ChainAt.cons partP604k18h18_18 (ChainAt.cons partP604k18h18_19 (ChainAt.cons partP604k18h18_20 (ChainAt.cons partP604k18h18_21 (chainP604k18h18_22)))))))) (ChainAt.cons partP604k18h18_90 (ChainAt.cons partP604k18h18_91 (ChainAt.cons partP604k18h18_92 (ChainAt.cons partP604k18h18_93 (ChainAt.cons partP604k18h18_94 (ChainAt.cons partP604k18h18_95 (ChainAt.cons partP604k18h18_96 (ChainAt.cons partP604k18h18_97 (ChainAt.cons partP604k18h18_98 (ChainAt.cons partP604k18h18_99 (ChainAt.cons partP604k18h18_100 (ChainAt.cons partP604k18h18_101 (chainP604k18h18_102)))))))))))))

private theorem chainP604k18h18_13 : ChainAt false policyP604k18h18 18 18 100146 0 1000000 :=
  ChainAt.cons partP604k18h18_13 (chainP604k18h18_14)

private theorem coverP604k18h18 : Covers false policyP604k18h18 18 18 :=
  ChainAt.cons partP604k18h18_0 (ChainAt.cons partP604k18h18_1 (ChainAt.cons partP604k18h18_2 (ChainAt.cons partP604k18h18_3 (ChainAt.cons partP604k18h18_4 (ChainAt.cons partP604k18h18_5 (ChainAt.cons partP604k18h18_6 (ChainAt.cons partP604k18h18_7 (ChainAt.cons partP604k18h18_8 (ChainAt.cons partP604k18h18_9 (ChainAt.cons partP604k18h18_10 (ChainAt.cons partP604k18h18_11 (ChainAt.cons partP604k18h18_12 (chainP604k18h18_13)))))))))))))

theorem rangeP604k18h18 : Section false 604 617 18 18 :=
  section_of (p:=10029) (u:=99007) (P:=37302) coverP604k18h18 tollP604k18h18 gainP604k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
