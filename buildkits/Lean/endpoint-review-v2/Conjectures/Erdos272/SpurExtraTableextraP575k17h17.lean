module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 575 to 582, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP575k17h17 : Mid.Policy := ⟨575, 582, 29, 17, 10173, 98567, false⟩

private theorem gainextraP575k17h17 : WorstPoint.Gram.checkGain false 17 34458 575 8 = true := by
  decide +kernel

private theorem tollextraP575k17h17 : WorstPoint.crestToll policyextraP575k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP575k17h17_0 : entry false policyextraP575k17h17 17 17 254000 167008 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_1 : entry false policyextraP575k17h17 17 17 167008 144281 4 1638667 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_2 : entry false policyextraP575k17h17 17 17 144281 132333 4 1523375 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_3 : entry false policyextraP575k17h17 17 17 132333 126079 4 1459107 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_4 : entry false policyextraP575k17h17 17 17 126079 122502 4 1424307 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_5 : entry false policyextraP575k17h17 17 17 122502 113847 4 1404013 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_6 : entry false policyextraP575k17h17 17 17 113847 106182 4 1353651 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_7 : entry false policyextraP575k17h17 17 17 106182 100762 4 1307425 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_8 : entry false policyextraP575k17h17 17 17 100762 97319 4 1273723 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_9 : entry false policyextraP575k17h17 17 17 97319 94989 4 1251841 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_10 : entry false policyextraP575k17h17 17 17 94989 93306 4 1236813 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_11 : entry false policyextraP575k17h17 17 17 93306 92253 4 1225843 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_12 : entry false policyextraP575k17h17 17 17 92253 91515 4 1218929 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_13 : entry false policyextraP575k17h17 17 17 91515 91060 4 1214059 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_14 : entry false policyextraP575k17h17 17 17 91060 90798 4 1211047 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_16 : entry false policyextraP575k17h17 17 17 90798 85248 4 1209311 0 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_17 : entry false policyextraP575k17h17 17 17 85248 82514 4 1171893 0 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_18 : entry false policyextraP575k17h17 17 17 82514 81169 4 1153013 0 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_19 : entry false policyextraP575k17h17 17 17 81169 80542 4 1143609 0 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_20 : entry false policyextraP575k17h17 17 17 80542 80245 4 1139199 0 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_22 : entry false policyextraP575k17h17 17 17 80245 77274 5 1137103 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_23 : entry false policyextraP575k17h17 17 17 77274 75340 5 1115931 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_24 : entry false policyextraP575k17h17 17 17 75340 73923 5 1101927 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_25 : entry false policyextraP575k17h17 17 17 73923 73073 5 1091553 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_26 : entry false policyextraP575k17h17 17 17 73073 72518 5 1085283 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_27 : entry false policyextraP575k17h17 17 17 72518 72176 5 1081169 0 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_29 : entry false policyextraP575k17h17 17 17 72176 70208 5 1078625 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_30 : entry false policyextraP575k17h17 17 17 70208 68879 5 1063873 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_31 : entry false policyextraP575k17h17 17 17 68879 67026 4 787597841390 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_32 : entry false policyextraP575k17h17 17 17 67026 64230 4 795501835076 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_33 : entry false policyextraP575k17h17 17 17 64230 60172 4 807495825240 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_34 : entry false policyextraP575k17h17 17 17 60172 54063 4 825039810238 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_35 : entry false policyextraP575k17h17 17 17 54063 44983 4 851769785828 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_36 : entry false policyextraP575k17h17 17 17 44983 31263 4 892245744612 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_37 : entry false policyextraP575k17h17 17 17 31263 9987 4 711254 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_38 : entry false policyextraP575k17h17 17 17 9987 0 2 403740 0 25249 = true := by
  decide +kernel

private theorem partextraP575k17h17_39 : entry false policyextraP575k17h17 17 17 72176 70567 5 1031933 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_40 : entry false policyextraP575k17h17 17 17 70567 69449 5 1018673 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_41 : entry false policyextraP575k17h17 17 17 69449 68755 5 1009351 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_42 : entry false policyextraP575k17h17 17 17 68755 68211 5 1003519 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_43 : entry false policyextraP575k17h17 17 17 68211 67827 5 998923 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_44 : entry false policyextraP575k17h17 17 17 67827 67591 5 995665 25249 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_46 : entry false policyextraP575k17h17 17 17 67591 64211 4 696417690072 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_47 : entry false policyextraP575k17h17 17 17 64211 59199 4 710681675088 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_48 : entry false policyextraP575k17h17 17 17 59199 51667 4 732031651250 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_49 : entry false policyextraP575k17h17 17 17 51667 40212 4 764585611062 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_50 : entry false policyextraP575k17h17 17 17 40212 22603 4 815231536024 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_51 : entry false policyextraP575k17h17 17 17 22603 0 3 457248 25249 37874 = true := by
  decide +kernel

private theorem partextraP575k17h17_52 : entry false policyextraP575k17h17 17 17 67591 65434 4 648527613826 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_53 : entry false policyextraP575k17h17 17 17 65434 62230 4 657549603144 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_54 : entry false policyextraP575k17h17 17 17 62230 57409 4 671031586498 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_55 : entry false policyextraP575k17h17 17 17 57409 50188 4 691497559464 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_56 : entry false policyextraP575k17h17 17 17 50188 39266 4 722579513490 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_57 : entry false policyextraP575k17h17 17 17 39266 22314 4 770611425686 37874 50499 = true := by
  decide +kernel

private theorem partextraP575k17h17_58 : entry false policyextraP575k17h17 17 17 22314 0 3 324228 37874 50499 = true := by
  decide +kernel

private theorem chainextraP575k17h17_57 : ChainAt false policyextraP575k17h17 17 17 39266 37874 50499 :=
  ChainAt.cons partextraP575k17h17_57 (ChainAt.endAt partextraP575k17h17_58)

private theorem chainextraP575k17h17_45 : ChainAt false policyextraP575k17h17 17 17 67591 25249 50499 :=
  ChainAt.split (mid:=37874) (ChainAt.cons partextraP575k17h17_46 (ChainAt.cons partextraP575k17h17_47 (ChainAt.cons partextraP575k17h17_48 (ChainAt.cons partextraP575k17h17_49 (ChainAt.cons partextraP575k17h17_50 (ChainAt.endAt partextraP575k17h17_51)))))) (ChainAt.cons partextraP575k17h17_52 (ChainAt.cons partextraP575k17h17_53 (ChainAt.cons partextraP575k17h17_54 (ChainAt.cons partextraP575k17h17_55 (ChainAt.cons partextraP575k17h17_56 (chainextraP575k17h17_57))))))

private theorem chainextraP575k17h17_28 : ChainAt false policyextraP575k17h17 17 17 72176 0 50499 :=
  ChainAt.split (mid:=25249) (ChainAt.cons partextraP575k17h17_29 (ChainAt.cons partextraP575k17h17_30 (ChainAt.cons partextraP575k17h17_31 (ChainAt.cons partextraP575k17h17_32 (ChainAt.cons partextraP575k17h17_33 (ChainAt.cons partextraP575k17h17_34 (ChainAt.cons partextraP575k17h17_35 (ChainAt.cons partextraP575k17h17_36 (ChainAt.cons partextraP575k17h17_37 (ChainAt.endAt partextraP575k17h17_38)))))))))) (ChainAt.cons partextraP575k17h17_39 (ChainAt.cons partextraP575k17h17_40 (ChainAt.cons partextraP575k17h17_41 (ChainAt.cons partextraP575k17h17_42 (ChainAt.cons partextraP575k17h17_43 (ChainAt.cons partextraP575k17h17_44 (chainextraP575k17h17_45)))))))

private theorem chainextraP575k17h17_27 : ChainAt false policyextraP575k17h17 17 17 72518 0 50499 :=
  ChainAt.cons partextraP575k17h17_27 (chainextraP575k17h17_28)

private theorem partextraP575k17h17_59 : entry false policyextraP575k17h17 17 17 80245 77899 5 1048467 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_60 : entry false policyextraP575k17h17 17 17 77899 76234 5 1028359 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_61 : entry false policyextraP575k17h17 17 17 76234 75176 5 1013819 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_62 : entry false policyextraP575k17h17 17 17 75176 74281 5 1004457 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_63 : entry false policyextraP575k17h17 17 17 74281 73707 5 996463 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_64 : entry false policyextraP575k17h17 17 17 73707 73317 5 991295 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_65 : entry false policyextraP575k17h17 17 17 73317 73070 5 987769 50499 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_67 : entry false policyextraP575k17h17 17 17 73070 71248 5 985527 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_68 : entry false policyextraP575k17h17 17 17 71248 69911 5 968815 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_69 : entry false policyextraP575k17h17 17 17 69911 69046 5 956343 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_70 : entry false policyextraP575k17h17 17 17 69046 68440 5 948175 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_71 : entry false policyextraP575k17h17 17 17 68440 68001 5 942405 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_72 : entry false policyextraP575k17h17 17 17 68001 67669 5 938201 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_73 : entry false policyextraP575k17h17 17 17 67669 67437 5 935007 50499 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_75 : entry false policyextraP575k17h17 17 17 67437 66267 5 932769 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_76 : entry false policyextraP575k17h17 17 17 66267 64563 4 606417527798 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_77 : entry false policyextraP575k17h17 17 17 64563 62076 4 613509518018 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_78 : entry false policyextraP575k17h17 17 17 62076 58342 4 623909503132 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_79 : entry false policyextraP575k17h17 17 17 58342 52819 4 639629479256 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_80 : entry false policyextraP575k17h17 17 17 52819 44424 4 663123439920 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_81 : entry false policyextraP575k17h17 17 17 44424 31530 4 699411367430 50499 63124 = true := by
  decide +kernel

private theorem partextraP575k17h17_82 : entry false policyextraP575k17h17 17 17 31530 9591 4 437698 50499 63124 = true := by
  decide +kernel

private theorem chainextraP575k17h17_83 : ChainAt false policyextraP575k17h17 17 17 9591 50499 63124 :=
  ChainAt.close (by decide +kernel : min 63124 (Maple.exteriorCost 9591) < 50499)

private theorem chainextraP575k17h17_78 : ChainAt false policyextraP575k17h17 17 17 62076 50499 63124 :=
  ChainAt.cons partextraP575k17h17_78 (ChainAt.cons partextraP575k17h17_79 (ChainAt.cons partextraP575k17h17_80 (ChainAt.cons partextraP575k17h17_81 (ChainAt.cons partextraP575k17h17_82 (chainextraP575k17h17_83)))))

private theorem partextraP575k17h17_84 : entry false policyextraP575k17h17 17 17 67437 66053 5 898325 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_85 : entry false policyextraP575k17h17 17 17 66053 64982 5 883771 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_86 : entry false policyextraP575k17h17 17 17 64982 63759 4 564365436676 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_87 : entry false policyextraP575k17h17 17 17 63759 61869 4 569431428438 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_88 : entry false policyextraP575k17h17 17 17 61869 59102 4 577285415240 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_89 : entry false policyextraP575k17h17 17 17 59102 54983 4 588843394796 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_90 : entry false policyextraP575k17h17 17 17 54983 48745 4 606179361466 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_91 : entry false policyextraP575k17h17 17 17 48745 39160 4 632739302308 63124 75749 = true := by
  decide +kernel

private theorem partextraP575k17h17_92 : entry false policyextraP575k17h17 17 17 39160 23627 4 501068 63124 75749 = true := by
  decide +kernel

private theorem chainextraP575k17h17_93 : ChainAt false policyextraP575k17h17 17 17 23627 63124 75749 :=
  ChainAt.close (by decide +kernel : min 75749 (Maple.exteriorCost 23627) < 63124)

private theorem chainextraP575k17h17_87 : ChainAt false policyextraP575k17h17 17 17 63759 63124 75749 :=
  ChainAt.cons partextraP575k17h17_87 (ChainAt.cons partextraP575k17h17_88 (ChainAt.cons partextraP575k17h17_89 (ChainAt.cons partextraP575k17h17_90 (ChainAt.cons partextraP575k17h17_91 (ChainAt.cons partextraP575k17h17_92 (chainextraP575k17h17_93))))))

private theorem chainextraP575k17h17_74 : ChainAt false policyextraP575k17h17 17 17 67437 50499 75749 :=
  ChainAt.split (mid:=63124) (ChainAt.cons partextraP575k17h17_75 (ChainAt.cons partextraP575k17h17_76 (ChainAt.cons partextraP575k17h17_77 (chainextraP575k17h17_78)))) (ChainAt.cons partextraP575k17h17_84 (ChainAt.cons partextraP575k17h17_85 (ChainAt.cons partextraP575k17h17_86 (chainextraP575k17h17_87))))

private theorem partextraP575k17h17_94 : entry false policyextraP575k17h17 17 17 73070 70869 5 921059 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_95 : entry false policyextraP575k17h17 17 17 70869 69244 5 897701 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_96 : entry false policyextraP575k17h17 17 17 69244 68041 5 879975 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_97 : entry false policyextraP575k17h17 17 17 68041 67153 5 866567 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_98 : entry false policyextraP575k17h17 17 17 67153 66453 5 856505 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_99 : entry false policyextraP575k17h17 17 17 66453 65889 5 848471 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_100 : entry false policyextraP575k17h17 17 17 65889 65487 5 841929 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_101 : entry false policyextraP575k17h17 17 17 65487 65219 5 837227 75749 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_103 : entry false policyextraP575k17h17 17 17 65219 63995 5 834075 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_104 : entry false policyextraP575k17h17 17 17 63995 63032 5 819487 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_105 : entry false policyextraP575k17h17 17 17 63032 61738 4 525271333050 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_106 : entry false policyextraP575k17h17 17 17 61738 59795 4 530617322328 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_107 : entry false policyextraP575k17h17 17 17 59795 56894 4 538671305462 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_108 : entry false policyextraP575k17h17 17 17 56894 52502 4 550757278324 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_109 : entry false policyextraP575k17h17 17 17 52502 45746 4 569205231646 75749 88374 = true := by
  decide +kernel

private theorem partextraP575k17h17_110 : entry false policyextraP575k17h17 17 17 45746 34872 4 597937139304 75749 88374 = true := by
  decide +kernel

private theorem chainextraP575k17h17_111 : ChainAt false policyextraP575k17h17 17 17 34872 75749 88374 :=
  ChainAt.close (by decide +kernel : min 88374 (Maple.exteriorCost 34872) < 75749)

private theorem chainextraP575k17h17_105 : ChainAt false policyextraP575k17h17 17 17 63032 75749 88374 :=
  ChainAt.cons partextraP575k17h17_105 (ChainAt.cons partextraP575k17h17_106 (ChainAt.cons partextraP575k17h17_107 (ChainAt.cons partextraP575k17h17_108 (ChainAt.cons partextraP575k17h17_109 (ChainAt.cons partextraP575k17h17_110 (chainextraP575k17h17_111))))))

private theorem partextraP575k17h17_112 : entry false policyextraP575k17h17 17 17 65219 63302 5 787175 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_113 : entry false policyextraP575k17h17 17 17 63302 61699 5 761335 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_114 : entry false policyextraP575k17h17 17 17 61699 60353 5 738811 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_115 : entry false policyextraP575k17h17 17 17 60353 58440 4 489377208544 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_116 : entry false policyextraP575k17h17 17 17 58440 55494 4 497275187226 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_117 : entry false policyextraP575k17h17 17 17 55494 50836 4 509503150850 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_118 : entry false policyextraP575k17h17 17 17 50836 43368 4 528995080720 88374 100999 = true := by
  decide +kernel

private theorem partextraP575k17h17_119 : entry false policyextraP575k17h17 17 17 43368 26419 4 560668876086 88374 100999 = true := by
  decide +kernel

private theorem chainextraP575k17h17_120 : ChainAt false policyextraP575k17h17 17 17 26419 88374 100999 :=
  ChainAt.close (by decide +kernel : min 100999 (Maple.exteriorCost 26419) < 88374)

private theorem chainextraP575k17h17_114 : ChainAt false policyextraP575k17h17 17 17 61699 88374 100999 :=
  ChainAt.cons partextraP575k17h17_114 (ChainAt.cons partextraP575k17h17_115 (ChainAt.cons partextraP575k17h17_116 (ChainAt.cons partextraP575k17h17_117 (ChainAt.cons partextraP575k17h17_118 (ChainAt.cons partextraP575k17h17_119 (chainextraP575k17h17_120))))))

private theorem chainextraP575k17h17_102 : ChainAt false policyextraP575k17h17 17 17 65219 75749 100999 :=
  ChainAt.split (mid:=88374) (ChainAt.cons partextraP575k17h17_103 (ChainAt.cons partextraP575k17h17_104 (chainextraP575k17h17_105))) (ChainAt.cons partextraP575k17h17_112 (ChainAt.cons partextraP575k17h17_113 (chainextraP575k17h17_114)))

private theorem chainextraP575k17h17_66 : ChainAt false policyextraP575k17h17 17 17 73070 50499 100999 :=
  ChainAt.split (mid:=75749) (ChainAt.cons partextraP575k17h17_67 (ChainAt.cons partextraP575k17h17_68 (ChainAt.cons partextraP575k17h17_69 (ChainAt.cons partextraP575k17h17_70 (ChainAt.cons partextraP575k17h17_71 (ChainAt.cons partextraP575k17h17_72 (ChainAt.cons partextraP575k17h17_73 (chainextraP575k17h17_74)))))))) (ChainAt.cons partextraP575k17h17_94 (ChainAt.cons partextraP575k17h17_95 (ChainAt.cons partextraP575k17h17_96 (ChainAt.cons partextraP575k17h17_97 (ChainAt.cons partextraP575k17h17_98 (ChainAt.cons partextraP575k17h17_99 (ChainAt.cons partextraP575k17h17_100 (ChainAt.cons partextraP575k17h17_101 (chainextraP575k17h17_102)))))))))

private theorem chainextraP575k17h17_64 : ChainAt false policyextraP575k17h17 17 17 73707 50499 100999 :=
  ChainAt.cons partextraP575k17h17_64 (ChainAt.cons partextraP575k17h17_65 (chainextraP575k17h17_66))

private theorem chainextraP575k17h17_21 : ChainAt false policyextraP575k17h17 17 17 80245 0 100999 :=
  ChainAt.split (mid:=50499) (ChainAt.cons partextraP575k17h17_22 (ChainAt.cons partextraP575k17h17_23 (ChainAt.cons partextraP575k17h17_24 (ChainAt.cons partextraP575k17h17_25 (ChainAt.cons partextraP575k17h17_26 (chainextraP575k17h17_27)))))) (ChainAt.cons partextraP575k17h17_59 (ChainAt.cons partextraP575k17h17_60 (ChainAt.cons partextraP575k17h17_61 (ChainAt.cons partextraP575k17h17_62 (ChainAt.cons partextraP575k17h17_63 (chainextraP575k17h17_64))))))

private theorem partextraP575k17h17_121 : entry false policyextraP575k17h17 17 17 90798 86994 4 1033997 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_122 : entry false policyextraP575k17h17 17 17 86994 84376 4 996389 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_123 : entry false policyextraP575k17h17 17 17 84376 82259 5 969431 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_124 : entry false policyextraP575k17h17 17 17 82259 80341 5 946915 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_125 : entry false policyextraP575k17h17 17 17 80341 78641 5 925907 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_126 : entry false policyextraP575k17h17 17 17 78641 77073 5 906761 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_127 : entry false policyextraP575k17h17 17 17 77073 75636 5 888627 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_128 : entry false policyextraP575k17h17 17 17 75636 74199 5 871573 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_129 : entry false policyextraP575k17h17 17 17 74199 72877 5 854071 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_130 : entry false policyextraP575k17h17 17 17 72877 71669 5 837541 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_131 : entry false policyextraP575k17h17 17 17 71669 70545 5 822049 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_132 : entry false policyextraP575k17h17 17 17 70545 69395 5 807275 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_133 : entry false policyextraP575k17h17 17 17 69395 68230 5 791775 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_134 : entry false policyextraP575k17h17 17 17 68230 67090 5 775641 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_135 : entry false policyextraP575k17h17 17 17 67090 65939 5 759399 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_136 : entry false policyextraP575k17h17 17 17 65939 64758 5 742503 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_137 : entry false policyextraP575k17h17 17 17 64758 63613 5 724593 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_138 : entry false policyextraP575k17h17 17 17 63613 62306 5 706619 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_139 : entry false policyextraP575k17h17 17 17 62306 60851 5 685277 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_140 : entry false policyextraP575k17h17 17 17 60851 59323 5 660343 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_141 : entry false policyextraP575k17h17 17 17 59323 57641 5 632591 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_142 : entry false policyextraP575k17h17 17 17 57641 55557 5 599785 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_143 : entry false policyextraP575k17h17 17 17 55557 52129 4 554888 100999 1000000 = true := by
  decide +kernel

private theorem partextraP575k17h17_144 : entry false policyextraP575k17h17 17 17 52129 44095 4 476628941230 100999 1000000 = true := by
  decide +kernel

private theorem chainextraP575k17h17_145 : ChainAt false policyextraP575k17h17 17 17 44095 100999 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44095) < 100999)

private theorem chainextraP575k17h17_132 : ChainAt false policyextraP575k17h17 17 17 70545 100999 1000000 :=
  ChainAt.cons partextraP575k17h17_132 (ChainAt.cons partextraP575k17h17_133 (ChainAt.cons partextraP575k17h17_134 (ChainAt.cons partextraP575k17h17_135 (ChainAt.cons partextraP575k17h17_136 (ChainAt.cons partextraP575k17h17_137 (ChainAt.cons partextraP575k17h17_138 (ChainAt.cons partextraP575k17h17_139 (ChainAt.cons partextraP575k17h17_140 (ChainAt.cons partextraP575k17h17_141 (ChainAt.cons partextraP575k17h17_142 (ChainAt.cons partextraP575k17h17_143 (ChainAt.cons partextraP575k17h17_144 (chainextraP575k17h17_145)))))))))))))

private theorem chainextraP575k17h17_15 : ChainAt false policyextraP575k17h17 17 17 90798 0 1000000 :=
  ChainAt.split (mid:=100999) (ChainAt.cons partextraP575k17h17_16 (ChainAt.cons partextraP575k17h17_17 (ChainAt.cons partextraP575k17h17_18 (ChainAt.cons partextraP575k17h17_19 (ChainAt.cons partextraP575k17h17_20 (chainextraP575k17h17_21)))))) (ChainAt.cons partextraP575k17h17_121 (ChainAt.cons partextraP575k17h17_122 (ChainAt.cons partextraP575k17h17_123 (ChainAt.cons partextraP575k17h17_124 (ChainAt.cons partextraP575k17h17_125 (ChainAt.cons partextraP575k17h17_126 (ChainAt.cons partextraP575k17h17_127 (ChainAt.cons partextraP575k17h17_128 (ChainAt.cons partextraP575k17h17_129 (ChainAt.cons partextraP575k17h17_130 (ChainAt.cons partextraP575k17h17_131 (chainextraP575k17h17_132))))))))))))

private theorem chainextraP575k17h17_13 : ChainAt false policyextraP575k17h17 17 17 91515 0 1000000 :=
  ChainAt.cons partextraP575k17h17_13 (ChainAt.cons partextraP575k17h17_14 (chainextraP575k17h17_15))

private theorem coverextraP575k17h17 : Covers false policyextraP575k17h17 17 17 :=
  ChainAt.cons partextraP575k17h17_0 (ChainAt.cons partextraP575k17h17_1 (ChainAt.cons partextraP575k17h17_2 (ChainAt.cons partextraP575k17h17_3 (ChainAt.cons partextraP575k17h17_4 (ChainAt.cons partextraP575k17h17_5 (ChainAt.cons partextraP575k17h17_6 (ChainAt.cons partextraP575k17h17_7 (ChainAt.cons partextraP575k17h17_8 (ChainAt.cons partextraP575k17h17_9 (ChainAt.cons partextraP575k17h17_10 (ChainAt.cons partextraP575k17h17_11 (ChainAt.cons partextraP575k17h17_12 (chainextraP575k17h17_13)))))))))))))

theorem rangeextraP575k17h17 : Section false 575 582 17 17 :=
  section_of (k:=17) (H:=17) (N:=575) (M:=582) (p:=10173) (u:=98567) (P:=34458) coverextraP575k17h17 tollextraP575k17h17 gainextraP575k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
