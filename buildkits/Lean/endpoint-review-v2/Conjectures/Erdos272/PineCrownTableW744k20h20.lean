module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 744 to 747, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW744k20h20 : Mid.Policy := ⟨744, 747, 8, 5, 9081, 98805, false⟩

private theorem gainW744k20h20 : WorstPoint.Gram.checkGain false 20 43463 744 4 = true := by
  decide +kernel

private theorem tollW744k20h20 : WorstPoint.hitToll policyW744k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW744k20h20_0 : entry false policyW744k20h20 20 20 254000 140866 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_1 : entry false policyW744k20h20 20 20 140866 123036 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_2 : entry false policyW744k20h20 20 20 123036 110344 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_3 : entry false policyW744k20h20 20 20 110344 101716 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_4 : entry false policyW744k20h20 20 20 101716 96701 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_5 : entry false policyW744k20h20 20 20 96701 94000 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_6 : entry false policyW744k20h20 20 20 94000 92493 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_7 : entry false policyW744k20h20 20 20 92493 91727 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_8 : entry false policyW744k20h20 20 20 91727 91274 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_10 : entry false policyW744k20h20 20 20 91274 86168 5 1999 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_11 : entry false policyW744k20h20 20 20 86168 83777 5 1999 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_12 : entry false policyW744k20h20 20 20 83777 82738 5 1999 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_13 : entry false policyW744k20h20 20 20 82738 82370 5 1999 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_14 : entry false policyW744k20h20 20 20 82370 80722 5 1292955 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_15 : entry false policyW744k20h20 20 20 80722 79571 5 1229533 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_16 : entry false policyW744k20h20 20 20 79571 78893 5 1202707 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_17 : entry false policyW744k20h20 20 20 78893 78496 5 1189269 0 101596 = true := by
  decide +kernel

private theorem partW744k20h20_19 : entry false policyW744k20h20 20 20 78496 75717 5 1181963 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_20 : entry false policyW744k20h20 20 20 75717 73347 5 1138454 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_21 : entry false policyW744k20h20 20 20 73347 69809 5 1107970 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_22 : entry false policyW744k20h20 20 20 69809 64665 5 1068992 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_23 : entry false policyW744k20h20 20 20 64665 57063 5 1020956 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_24 : entry false policyW744k20h20 20 20 57063 45906 5 958316 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_25 : entry false policyW744k20h20 20 20 45906 28366 5 859828 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_26 : entry false policyW744k20h20 20 20 28366 0 4 676490 0 50798 = true := by
  decide +kernel

private theorem partW744k20h20_27 : entry false policyW744k20h20 20 20 78496 77835 5 1181963 50798 101596 = true := by
  decide +kernel

private theorem partW744k20h20_28 : entry false policyW744k20h20 20 20 77835 77503 5 1170539 50798 101596 = true := by
  decide +kernel

private theorem partW744k20h20_30 : entry false policyW744k20h20 20 20 77503 75734 5 1165097 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_31 : entry false policyW744k20h20 20 20 75734 73855 5 1138690 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_32 : entry false policyW744k20h20 20 20 73855 71049 5 1114142 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_33 : entry false policyW744k20h20 20 20 71049 66962 5 1081956 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_34 : entry false policyW744k20h20 20 20 66962 60937 5 1041418 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_35 : entry false policyW744k20h20 20 20 60937 51912 5 990218 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_36 : entry false policyW744k20h20 20 20 51912 38068 5 914170 50798 76197 = true := by
  decide +kernel

private theorem partW744k20h20_37 : entry false policyW744k20h20 20 20 38068 14639 5 783242 50798 76197 = true := by
  decide +kernel

private theorem chainW744k20h20_38 : ChainAt false policyW744k20h20 20 20 14639 50798 76197 :=
  ChainAt.close (by decide +kernel : min 76197 (Maple.exteriorCost 14639) < 50798)

private theorem chainW744k20h20_35 : ChainAt false policyW744k20h20 20 20 60937 50798 76197 :=
  ChainAt.cons partW744k20h20_35 (ChainAt.cons partW744k20h20_36 (ChainAt.cons partW744k20h20_37 (chainW744k20h20_38)))

private theorem partW744k20h20_39 : entry false policyW744k20h20 20 20 77503 76595 5 1165097 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_40 : entry false policyW744k20h20 20 20 76595 75912 5 1151056 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_41 : entry false policyW744k20h20 20 20 75912 74955 5 1141180 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_42 : entry false policyW744k20h20 20 20 74955 73538 5 1128152 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_43 : entry false policyW744k20h20 20 20 73538 71300 5 1110270 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_44 : entry false policyW744k20h20 20 20 71300 67961 5 1084664 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_45 : entry false policyW744k20h20 20 20 67961 62986 5 1050784 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_46 : entry false policyW744k20h20 20 20 62986 55397 5 1006816 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_47 : entry false policyW744k20h20 20 20 55397 43575 5 944264 76197 101596 = true := by
  decide +kernel

private theorem partW744k20h20_48 : entry false policyW744k20h20 20 20 43575 22709 5 837786 76197 101596 = true := by
  decide +kernel

private theorem chainW744k20h20_49 : ChainAt false policyW744k20h20 20 20 22709 76197 101596 :=
  ChainAt.close (by decide +kernel : min 101596 (Maple.exteriorCost 22709) < 76197)

private theorem chainW744k20h20_44 : ChainAt false policyW744k20h20 20 20 71300 76197 101596 :=
  ChainAt.cons partW744k20h20_44 (ChainAt.cons partW744k20h20_45 (ChainAt.cons partW744k20h20_46 (ChainAt.cons partW744k20h20_47 (ChainAt.cons partW744k20h20_48 (chainW744k20h20_49)))))

private theorem chainW744k20h20_29 : ChainAt false policyW744k20h20 20 20 77503 50798 101596 :=
  ChainAt.split (mid:=76197) (ChainAt.cons partW744k20h20_30 (ChainAt.cons partW744k20h20_31 (ChainAt.cons partW744k20h20_32 (ChainAt.cons partW744k20h20_33 (ChainAt.cons partW744k20h20_34 (chainW744k20h20_35)))))) (ChainAt.cons partW744k20h20_39 (ChainAt.cons partW744k20h20_40 (ChainAt.cons partW744k20h20_41 (ChainAt.cons partW744k20h20_42 (ChainAt.cons partW744k20h20_43 (chainW744k20h20_44))))))

private theorem chainW744k20h20_18 : ChainAt false policyW744k20h20 20 20 78496 0 101596 :=
  ChainAt.split (mid:=50798) (ChainAt.cons partW744k20h20_19 (ChainAt.cons partW744k20h20_20 (ChainAt.cons partW744k20h20_21 (ChainAt.cons partW744k20h20_22 (ChainAt.cons partW744k20h20_23 (ChainAt.cons partW744k20h20_24 (ChainAt.cons partW744k20h20_25 (ChainAt.endAt partW744k20h20_26)))))))) (ChainAt.cons partW744k20h20_27 (ChainAt.cons partW744k20h20_28 (chainW744k20h20_29)))

private theorem chainW744k20h20_13 : ChainAt false policyW744k20h20 20 20 82738 0 101596 :=
  ChainAt.cons partW744k20h20_13 (ChainAt.cons partW744k20h20_14 (ChainAt.cons partW744k20h20_15 (ChainAt.cons partW744k20h20_16 (ChainAt.cons partW744k20h20_17 (chainW744k20h20_18)))))

private theorem partW744k20h20_50 : entry false policyW744k20h20 20 20 91274 90017 5 1999 101596 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_51 : entry false policyW744k20h20 20 20 90017 88969 5 1999 101596 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_52 : entry false policyW744k20h20 20 20 88969 88367 5 1999 101596 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_53 : entry false policyW744k20h20 20 20 88367 88083 5 1999 101596 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_55 : entry false policyW744k20h20 20 20 88083 85678 5 1999 101596 148409 = true := by
  decide +kernel

private theorem partW744k20h20_56 : entry false policyW744k20h20 20 20 85678 84631 5 1999 101596 148409 = true := by
  decide +kernel

private theorem partW744k20h20_57 : entry false policyW744k20h20 20 20 84631 83987 5 1999 101596 148409 = true := by
  decide +kernel

private theorem partW744k20h20_58 : entry false policyW744k20h20 20 20 83987 83755 5 1999 101596 148409 = true := by
  decide +kernel

private theorem partW744k20h20_60 : entry false policyW744k20h20 20 20 83755 82229 5 1999 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_61 : entry false policyW744k20h20 20 20 82229 80013 5 1284013 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_62 : entry false policyW744k20h20 20 20 80013 78562 5 1212285 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_63 : entry false policyW744k20h20 20 20 78562 77732 5 1183153 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_64 : entry false policyW744k20h20 20 20 77732 77278 5 1168831 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_65 : entry false policyW744k20h20 20 20 77278 77030 5 1161509 101596 125002 = true := by
  decide +kernel

private theorem partW744k20h20_67 : entry false policyW744k20h20 20 20 77030 75679 5 1157641 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_68 : entry false policyW744k20h20 20 20 75679 74026 5 1137926 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_69 : entry false policyW744k20h20 20 20 74026 71589 5 1116260 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_70 : entry false policyW744k20h20 20 20 71589 67860 5 1087818 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_71 : entry false policyW744k20h20 20 20 67860 62076 5 1049822 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_72 : entry false policyW744k20h20 20 20 62076 52978 5 999404 101596 113299 = true := by
  decide +kernel

private theorem partW744k20h20_73 : entry false policyW744k20h20 20 20 52978 37360 5 923480 101596 113299 = true := by
  decide +kernel

private theorem chainW744k20h20_74 : ChainAt false policyW744k20h20 20 20 37360 101596 113299 :=
  ChainAt.close (by decide +kernel : min 113299 (Maple.exteriorCost 37360) < 101596)

private theorem chainW744k20h20_67 : ChainAt false policyW744k20h20 20 20 77030 101596 113299 :=
  ChainAt.cons partW744k20h20_67 (ChainAt.cons partW744k20h20_68 (ChainAt.cons partW744k20h20_69 (ChainAt.cons partW744k20h20_70 (ChainAt.cons partW744k20h20_71 (ChainAt.cons partW744k20h20_72 (ChainAt.cons partW744k20h20_73 (chainW744k20h20_74)))))))

private theorem partW744k20h20_75 : entry false policyW744k20h20 20 20 77030 75847 5 1157641 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_76 : entry false policyW744k20h20 20 20 75847 74421 5 1140268 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_77 : entry false policyW744k20h20 20 20 74421 72287 5 1121234 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_78 : entry false policyW744k20h20 20 20 72287 68949 5 1095612 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_79 : entry false policyW744k20h20 20 20 68949 63739 5 1060366 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_80 : entry false policyW744k20h20 20 20 63739 55241 5 1013080 113299 125002 = true := by
  decide +kernel

private theorem partW744k20h20_81 : entry false policyW744k20h20 20 20 55241 39550 5 942938 113299 125002 = true := by
  decide +kernel

private theorem chainW744k20h20_82 : ChainAt false policyW744k20h20 20 20 39550 113299 125002 :=
  ChainAt.close (by decide +kernel : min 125002 (Maple.exteriorCost 39550) < 113299)

private theorem chainW744k20h20_75 : ChainAt false policyW744k20h20 20 20 77030 113299 125002 :=
  ChainAt.cons partW744k20h20_75 (ChainAt.cons partW744k20h20_76 (ChainAt.cons partW744k20h20_77 (ChainAt.cons partW744k20h20_78 (ChainAt.cons partW744k20h20_79 (ChainAt.cons partW744k20h20_80 (ChainAt.cons partW744k20h20_81 (chainW744k20h20_82)))))))

private theorem chainW744k20h20_66 : ChainAt false policyW744k20h20 20 20 77030 101596 125002 :=
  ChainAt.split (mid:=113299) (chainW744k20h20_67) (chainW744k20h20_75)

private theorem partW744k20h20_83 : entry false policyW744k20h20 20 20 83755 82655 5 1999 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_84 : entry false policyW744k20h20 20 20 82655 82146 5 1999 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_85 : entry false policyW744k20h20 20 20 82146 80187 5 1279477 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_86 : entry false policyW744k20h20 20 20 80187 78920 5 1216277 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_87 : entry false policyW744k20h20 20 20 78920 78132 5 1189779 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_88 : entry false policyW744k20h20 20 20 78132 77667 5 1175567 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_89 : entry false policyW744k20h20 20 20 77667 77416 5 1167763 125002 148409 = true := by
  decide +kernel

private theorem partW744k20h20_91 : entry false policyW744k20h20 20 20 77416 76256 5 1163701 125002 136705 = true := by
  decide +kernel

private theorem partW744k20h20_92 : entry false policyW744k20h20 20 20 76256 75160 5 1146088 125002 136705 = true := by
  decide +kernel

private theorem partW744k20h20_93 : entry false policyW744k20h20 20 20 75160 73440 5 1130870 125002 136705 = true := by
  decide +kernel

private theorem partW744k20h20_94 : entry false policyW744k20h20 20 20 73440 70552 5 1109086 125002 136705 = true := by
  decide +kernel

private theorem partW744k20h20_95 : entry false policyW744k20h20 20 20 70552 65947 5 1076680 125002 136705 = true := by
  decide +kernel

private theorem partW744k20h20_96 : entry false policyW744k20h20 20 20 65947 58396 5 1032202 125002 136705 = true := by
  decide +kernel

private theorem chainW744k20h20_97 : ChainAt false policyW744k20h20 20 20 58396 125002 136705 :=
  ChainAt.close (by decide +kernel : min 136705 (Maple.exteriorCost 58396) < 125002)

private theorem partW744k20h20_98 : entry false policyW744k20h20 20 20 77416 76152 5 1163701 136705 148409 = true := by
  decide +kernel

private theorem partW744k20h20_99 : entry false policyW744k20h20 20 20 76152 74887 5 1144590 136705 148409 = true := by
  decide +kernel

private theorem partW744k20h20_100 : entry false policyW744k20h20 20 20 74887 72912 5 1127258 136705 148409 = true := by
  decide +kernel

private theorem partW744k20h20_101 : entry false policyW744k20h20 20 20 72912 69347 5 1102818 136705 148409 = true := by
  decide +kernel

private theorem partW744k20h20_102 : entry false policyW744k20h20 20 20 69347 63379 5 1064324 136705 148409 = true := by
  decide +kernel

private theorem chainW744k20h20_103 : ChainAt false policyW744k20h20 20 20 63379 136705 148409 :=
  ChainAt.close (by decide +kernel : min 148409 (Maple.exteriorCost 63379) < 136705)

private theorem chainW744k20h20_90 : ChainAt false policyW744k20h20 20 20 77416 125002 148409 :=
  ChainAt.split (mid:=136705) (ChainAt.cons partW744k20h20_91 (ChainAt.cons partW744k20h20_92 (ChainAt.cons partW744k20h20_93 (ChainAt.cons partW744k20h20_94 (ChainAt.cons partW744k20h20_95 (ChainAt.cons partW744k20h20_96 (chainW744k20h20_97))))))) (ChainAt.cons partW744k20h20_98 (ChainAt.cons partW744k20h20_99 (ChainAt.cons partW744k20h20_100 (ChainAt.cons partW744k20h20_101 (ChainAt.cons partW744k20h20_102 (chainW744k20h20_103))))))

private theorem chainW744k20h20_59 : ChainAt false policyW744k20h20 20 20 83755 101596 148409 :=
  ChainAt.split (mid:=125002) (ChainAt.cons partW744k20h20_60 (ChainAt.cons partW744k20h20_61 (ChainAt.cons partW744k20h20_62 (ChainAt.cons partW744k20h20_63 (ChainAt.cons partW744k20h20_64 (ChainAt.cons partW744k20h20_65 (chainW744k20h20_66))))))) (ChainAt.cons partW744k20h20_83 (ChainAt.cons partW744k20h20_84 (ChainAt.cons partW744k20h20_85 (ChainAt.cons partW744k20h20_86 (ChainAt.cons partW744k20h20_87 (ChainAt.cons partW744k20h20_88 (ChainAt.cons partW744k20h20_89 (chainW744k20h20_90))))))))

private theorem partW744k20h20_104 : entry false policyW744k20h20 20 20 88083 86261 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_105 : entry false policyW744k20h20 20 20 86261 85019 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_106 : entry false policyW744k20h20 20 20 85019 84244 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_107 : entry false policyW744k20h20 20 20 84244 83579 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_108 : entry false policyW744k20h20 20 20 83579 83122 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_109 : entry false policyW744k20h20 20 20 83122 82831 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_110 : entry false policyW744k20h20 20 20 82831 82610 5 1999 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_111 : entry false policyW744k20h20 20 20 82610 81103 5 1319033 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_112 : entry false policyW744k20h20 20 20 81103 79477 5 1240149 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_113 : entry false policyW744k20h20 20 20 79477 78088 5 1200761 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_114 : entry false policyW744k20h20 20 20 78088 76906 5 1174813 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_115 : entry false policyW744k20h20 20 20 76906 75839 5 1155739 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_116 : entry false policyW744k20h20 20 20 75839 74157 5 1140156 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_117 : entry false policyW744k20h20 20 20 74157 71096 5 1117896 148409 1000000 = true := by
  decide +kernel

private theorem partW744k20h20_118 : entry false policyW744k20h20 20 20 71096 64783 5 1082462 148409 1000000 = true := by
  decide +kernel

private theorem chainW744k20h20_119 : ChainAt false policyW744k20h20 20 20 64783 148409 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 64783) < 148409)

private theorem chainW744k20h20_116 : ChainAt false policyW744k20h20 20 20 75839 148409 1000000 :=
  ChainAt.cons partW744k20h20_116 (ChainAt.cons partW744k20h20_117 (ChainAt.cons partW744k20h20_118 (chainW744k20h20_119)))

private theorem chainW744k20h20_54 : ChainAt false policyW744k20h20 20 20 88083 101596 1000000 :=
  ChainAt.split (mid:=148409) (ChainAt.cons partW744k20h20_55 (ChainAt.cons partW744k20h20_56 (ChainAt.cons partW744k20h20_57 (ChainAt.cons partW744k20h20_58 (chainW744k20h20_59))))) (ChainAt.cons partW744k20h20_104 (ChainAt.cons partW744k20h20_105 (ChainAt.cons partW744k20h20_106 (ChainAt.cons partW744k20h20_107 (ChainAt.cons partW744k20h20_108 (ChainAt.cons partW744k20h20_109 (ChainAt.cons partW744k20h20_110 (ChainAt.cons partW744k20h20_111 (ChainAt.cons partW744k20h20_112 (ChainAt.cons partW744k20h20_113 (ChainAt.cons partW744k20h20_114 (ChainAt.cons partW744k20h20_115 (chainW744k20h20_116)))))))))))))

private theorem chainW744k20h20_53 : ChainAt false policyW744k20h20 20 20 88367 101596 1000000 :=
  ChainAt.cons partW744k20h20_53 (chainW744k20h20_54)

private theorem chainW744k20h20_9 : ChainAt false policyW744k20h20 20 20 91274 0 1000000 :=
  ChainAt.split (mid:=101596) (ChainAt.cons partW744k20h20_10 (ChainAt.cons partW744k20h20_11 (ChainAt.cons partW744k20h20_12 (chainW744k20h20_13)))) (ChainAt.cons partW744k20h20_50 (ChainAt.cons partW744k20h20_51 (ChainAt.cons partW744k20h20_52 (chainW744k20h20_53))))

private theorem coverW744k20h20 : Covers false policyW744k20h20 20 20 :=
  ChainAt.cons partW744k20h20_0 (ChainAt.cons partW744k20h20_1 (ChainAt.cons partW744k20h20_2 (ChainAt.cons partW744k20h20_3 (ChainAt.cons partW744k20h20_4 (ChainAt.cons partW744k20h20_5 (ChainAt.cons partW744k20h20_6 (ChainAt.cons partW744k20h20_7 (ChainAt.cons partW744k20h20_8 (chainW744k20h20_9)))))))))

theorem rangeW744k20h20 : Section false 744 747 20 20 :=
  section_of (p:=9081) (u:=98805) (P:=43463) coverW744k20h20 tollW744k20h20 gainW744k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
