module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 590 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP590k18h18 : Mid.Policy := ⟨590, 603, 29, 18, 10273, 99122, false⟩

private theorem gainextraP590k18h18 : WorstPoint.Gram.checkGain false 18 36851 590 14 = true := by
  decide +kernel

private theorem tollextraP590k18h18 : WorstPoint.crestToll policyextraP590k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP590k18h18_0 : entry false policyextraP590k18h18 18 18 254000 170152 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_1 : entry false policyextraP590k18h18 18 18 170152 147988 4 1653981 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_2 : entry false policyextraP590k18h18 18 18 147988 137061 4 1542771 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_3 : entry false policyextraP590k18h18 18 18 137061 131658 4 1484873 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_4 : entry false policyextraP590k18h18 18 18 131658 128886 4 1455391 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_5 : entry false policyextraP590k18h18 18 18 128886 127571 4 1440029 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_6 : entry false policyextraP590k18h18 18 18 127571 126971 4 1432685 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_7 : entry false policyextraP590k18h18 18 18 126971 126443 4 1429321 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_8 : entry false policyextraP590k18h18 18 18 126443 126206 4 1426355 0 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_10 : entry false policyextraP590k18h18 18 18 126206 115819 4 1425021 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_11 : entry false policyextraP590k18h18 18 18 115819 105268 5 1365289 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_12 : entry false policyextraP590k18h18 18 18 105268 98234 5 1301803 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_13 : entry false policyextraP590k18h18 18 18 98234 93792 5 1257695 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_14 : entry false policyextraP590k18h18 18 18 93792 91058 5 1229021 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_15 : entry false policyextraP590k18h18 18 18 91058 89451 5 1211035 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_16 : entry false policyextraP590k18h18 18 18 89451 88564 5 1200337 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_17 : entry false policyextraP590k18h18 18 18 88564 88054 5 1194391 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_18 : entry false policyextraP590k18h18 18 18 88054 87681 5 1190957 0 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_20 : entry false policyextraP590k18h18 18 18 87681 83315 5 1188441 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_21 : entry false policyextraP590k18h18 18 18 83315 80861 5 1158575 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_22 : entry false policyextraP590k18h18 18 18 80861 79410 5 1141445 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_23 : entry false policyextraP590k18h18 18 18 79410 78579 5 1131193 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_24 : entry false policyextraP590k18h18 18 18 78579 78112 5 1125279 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_25 : entry false policyextraP590k18h18 18 18 78112 77867 5 1121943 0 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_27 : entry false policyextraP590k18h18 18 18 77867 72878 4 748043868230 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_28 : entry false policyextraP590k18h18 18 18 72878 66130 4 768961852798 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_29 : entry false policyextraP590k18h18 18 18 66130 57017 4 797623830254 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_30 : entry false policyextraP590k18h18 18 18 57017 44771 4 837045796174 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_31 : entry false policyextraP590k18h18 18 18 44771 28223 4 891399741766 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_32 : entry false policyextraP590k18h18 18 18 28223 1151 4 675990 0 37039 = true := by
  decide +kernel

private theorem partextraP590k18h18_33 : entry false policyextraP590k18h18 18 18 1151 0 2 139706 0 37039 = true := by
  decide +kernel

private theorem chainextraP590k18h18_27 : ChainAt false policyextraP590k18h18 18 18 77867 0 37039 :=
  ChainAt.cons partextraP590k18h18_27 (ChainAt.cons partextraP590k18h18_28 (ChainAt.cons partextraP590k18h18_29 (ChainAt.cons partextraP590k18h18_30 (ChainAt.cons partextraP590k18h18_31 (ChainAt.cons partextraP590k18h18_32 (ChainAt.endAt partextraP590k18h18_33))))))

private theorem partextraP590k18h18_34 : entry false policyextraP590k18h18 18 18 77867 76022 5 1055345 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_35 : entry false policyextraP590k18h18 18 18 76022 74820 5 1040123 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_36 : entry false policyextraP590k18h18 18 18 74820 73487 4 620095650168 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_37 : entry false policyextraP590k18h18 18 18 73487 71728 4 625577644382 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_38 : entry false policyextraP590k18h18 18 18 71728 69498 4 632835636560 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_39 : entry false policyextraP590k18h18 18 18 69498 66564 4 642077626324 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_40 : entry false policyextraP590k18h18 18 18 66564 62739 4 654303612268 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_41 : entry false policyextraP590k18h18 18 18 62739 57795 4 670363592834 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_42 : entry false policyextraP590k18h18 18 18 57795 51217 4 691321565574 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_43 : entry false policyextraP590k18h18 18 18 51217 42363 4 805160 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_44 : entry false policyextraP590k18h18 18 18 42363 28006 4 700160 37039 74078 = true := by
  decide +kernel

private theorem partextraP590k18h18_45 : entry false policyextraP590k18h18 18 18 28006 1494 4 474654 37039 74078 = true := by
  decide +kernel

private theorem chainextraP590k18h18_46 : ChainAt false policyextraP590k18h18 18 18 1494 37039 74078 :=
  ChainAt.close (by decide +kernel : min 74078 (Maple.exteriorCost 1494) < 37039)

private theorem chainextraP590k18h18_34 : ChainAt false policyextraP590k18h18 18 18 77867 37039 74078 :=
  ChainAt.cons partextraP590k18h18_34 (ChainAt.cons partextraP590k18h18_35 (ChainAt.cons partextraP590k18h18_36 (ChainAt.cons partextraP590k18h18_37 (ChainAt.cons partextraP590k18h18_38 (ChainAt.cons partextraP590k18h18_39 (ChainAt.cons partextraP590k18h18_40 (ChainAt.cons partextraP590k18h18_41 (ChainAt.cons partextraP590k18h18_42 (ChainAt.cons partextraP590k18h18_43 (ChainAt.cons partextraP590k18h18_44 (ChainAt.cons partextraP590k18h18_45 (chainextraP590k18h18_46))))))))))))

private theorem chainextraP590k18h18_26 : ChainAt false policyextraP590k18h18 18 18 77867 0 74078 :=
  ChainAt.split (mid:=37039) (chainextraP590k18h18_27) (chainextraP590k18h18_34)

private theorem partextraP590k18h18_47 : entry false policyextraP590k18h18 18 18 87681 84279 5 1064421 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_48 : entry false policyextraP590k18h18 18 18 84279 82187 5 1034083 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_49 : entry false policyextraP590k18h18 18 18 82187 80793 5 1014897 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_50 : entry false policyextraP590k18h18 18 18 80793 79916 5 1001873 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_51 : entry false policyextraP590k18h18 18 18 79916 79344 5 993575 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_52 : entry false policyextraP590k18h18 18 18 79344 78976 5 988119 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_53 : entry false policyextraP590k18h18 18 18 78976 78752 5 984589 74078 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_55 : entry false policyextraP590k18h18 18 18 78752 76526 5 982433 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_56 : entry false policyextraP590k18h18 18 18 76526 75113 5 960701 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_57 : entry false policyextraP590k18h18 18 18 75113 74134 5 946597 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_58 : entry false policyextraP590k18h18 18 18 74134 73508 5 936677 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_59 : entry false policyextraP590k18h18 18 18 73508 73099 5 930267 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_60 : entry false policyextraP590k18h18 18 18 73099 72844 5 926051 74078 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_62 : entry false policyextraP590k18h18 18 18 72844 70550 5 448691372100 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_63 : entry false policyextraP590k18h18 18 18 70550 67508 5 457795357030 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_64 : entry false policyextraP590k18h18 18 18 67508 63377 5 469931335848 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_65 : entry false policyextraP590k18h18 18 18 63377 57863 5 486531304538 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_66 : entry false policyextraP590k18h18 18 18 57863 50255 5 508907256994 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_67 : entry false policyextraP590k18h18 18 18 50255 39552 5 540207175484 74078 92597 = true := by
  decide +kernel

private theorem partextraP590k18h18_68 : entry false policyextraP590k18h18 18 18 39552 19672 5 585118986590 74078 92597 = true := by
  decide +kernel

private theorem chainextraP590k18h18_69 : ChainAt false policyextraP590k18h18 18 18 19672 74078 92597 :=
  ChainAt.close (by decide +kernel : min 92597 (Maple.exteriorCost 19672) < 74078)

private theorem chainextraP590k18h18_68 : ChainAt false policyextraP590k18h18 18 18 39552 74078 92597 :=
  ChainAt.cons partextraP590k18h18_68 (chainextraP590k18h18_69)

private theorem partextraP590k18h18_70 : entry false policyextraP590k18h18 18 18 72844 70912 5 866709 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_71 : entry false policyextraP590k18h18 18 18 70912 69501 5 388317231814 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_72 : entry false policyextraP590k18h18 18 18 69501 67569 5 393881219892 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_73 : entry false policyextraP590k18h18 18 18 67569 64936 5 401525202786 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_74 : entry false policyextraP590k18h18 18 18 64936 61328 5 411989177808 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_75 : entry false policyextraP590k18h18 18 18 61328 56270 5 426417139794 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_76 : entry false policyextraP590k18h18 18 18 56270 49050 5 446821076288 92597 111117 = true := by
  decide +kernel

private theorem partextraP590k18h18_77 : entry false policyextraP590k18h18 18 18 49050 35313 5 476318945372 92597 111117 = true := by
  decide +kernel

private theorem chainextraP590k18h18_78 : ChainAt false policyextraP590k18h18 18 18 35313 92597 111117 :=
  ChainAt.close (by decide +kernel : min 111117 (Maple.exteriorCost 35313) < 92597)

private theorem chainextraP590k18h18_76 : ChainAt false policyextraP590k18h18 18 18 56270 92597 111117 :=
  ChainAt.cons partextraP590k18h18_76 (ChainAt.cons partextraP590k18h18_77 (chainextraP590k18h18_78))

private theorem chainextraP590k18h18_61 : ChainAt false policyextraP590k18h18 18 18 72844 74078 111117 :=
  ChainAt.split (mid:=92597) (ChainAt.cons partextraP590k18h18_62 (ChainAt.cons partextraP590k18h18_63 (ChainAt.cons partextraP590k18h18_64 (ChainAt.cons partextraP590k18h18_65 (ChainAt.cons partextraP590k18h18_66 (ChainAt.cons partextraP590k18h18_67 (chainextraP590k18h18_68))))))) (ChainAt.cons partextraP590k18h18_70 (ChainAt.cons partextraP590k18h18_71 (ChainAt.cons partextraP590k18h18_72 (ChainAt.cons partextraP590k18h18_73 (ChainAt.cons partextraP590k18h18_74 (ChainAt.cons partextraP590k18h18_75 (chainextraP590k18h18_76)))))))

private theorem partextraP590k18h18_79 : entry false policyextraP590k18h18 18 18 78752 75520 5 874683 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_80 : entry false policyextraP590k18h18 18 18 75520 73191 5 833501 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_81 : entry false policyextraP590k18h18 18 18 73191 71330 5 802003 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_82 : entry false policyextraP590k18h18 18 18 71330 69935 5 775537 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_83 : entry false policyextraP590k18h18 18 18 69935 68863 5 754831 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_84 : entry false policyextraP590k18h18 18 18 68863 67866 5 738349 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_85 : entry false policyextraP590k18h18 18 18 67866 66996 5 722531 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_86 : entry false policyextraP590k18h18 18 18 66996 66121 5 708303 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_87 : entry false policyextraP590k18h18 18 18 66121 65270 5 693555 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_88 : entry false policyextraP590k18h18 18 18 65270 64435 5 678753 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_89 : entry false policyextraP590k18h18 18 18 64435 62944 5 663742 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_90 : entry false policyextraP590k18h18 18 18 62944 60173 5 635570 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_91 : entry false policyextraP590k18h18 18 18 60173 54458 5 363170940432 111117 148157 = true := by
  decide +kernel

private theorem partextraP590k18h18_92 : entry false policyextraP590k18h18 18 18 54458 40690 5 386078790582 111117 148157 = true := by
  decide +kernel

private theorem chainextraP590k18h18_93 : ChainAt false policyextraP590k18h18 18 18 40690 111117 148157 :=
  ChainAt.close (by decide +kernel : min 148157 (Maple.exteriorCost 40690) < 111117)

private theorem chainextraP590k18h18_92 : ChainAt false policyextraP590k18h18 18 18 54458 111117 148157 :=
  ChainAt.cons partextraP590k18h18_92 (chainextraP590k18h18_93)

private theorem chainextraP590k18h18_54 : ChainAt false policyextraP590k18h18 18 18 78752 74078 148157 :=
  ChainAt.split (mid:=111117) (ChainAt.cons partextraP590k18h18_55 (ChainAt.cons partextraP590k18h18_56 (ChainAt.cons partextraP590k18h18_57 (ChainAt.cons partextraP590k18h18_58 (ChainAt.cons partextraP590k18h18_59 (ChainAt.cons partextraP590k18h18_60 (chainextraP590k18h18_61))))))) (ChainAt.cons partextraP590k18h18_79 (ChainAt.cons partextraP590k18h18_80 (ChainAt.cons partextraP590k18h18_81 (ChainAt.cons partextraP590k18h18_82 (ChainAt.cons partextraP590k18h18_83 (ChainAt.cons partextraP590k18h18_84 (ChainAt.cons partextraP590k18h18_85 (ChainAt.cons partextraP590k18h18_86 (ChainAt.cons partextraP590k18h18_87 (ChainAt.cons partextraP590k18h18_88 (ChainAt.cons partextraP590k18h18_89 (ChainAt.cons partextraP590k18h18_90 (ChainAt.cons partextraP590k18h18_91 (chainextraP590k18h18_92))))))))))))))

private theorem chainextraP590k18h18_19 : ChainAt false policyextraP590k18h18 18 18 87681 0 148157 :=
  ChainAt.split (mid:=74078) (ChainAt.cons partextraP590k18h18_20 (ChainAt.cons partextraP590k18h18_21 (ChainAt.cons partextraP590k18h18_22 (ChainAt.cons partextraP590k18h18_23 (ChainAt.cons partextraP590k18h18_24 (ChainAt.cons partextraP590k18h18_25 (chainextraP590k18h18_26))))))) (ChainAt.cons partextraP590k18h18_47 (ChainAt.cons partextraP590k18h18_48 (ChainAt.cons partextraP590k18h18_49 (ChainAt.cons partextraP590k18h18_50 (ChainAt.cons partextraP590k18h18_51 (ChainAt.cons partextraP590k18h18_52 (ChainAt.cons partextraP590k18h18_53 (chainextraP590k18h18_54))))))))

private theorem chainextraP590k18h18_13 : ChainAt false policyextraP590k18h18 18 18 98234 0 148157 :=
  ChainAt.cons partextraP590k18h18_13 (ChainAt.cons partextraP590k18h18_14 (ChainAt.cons partextraP590k18h18_15 (ChainAt.cons partextraP590k18h18_16 (ChainAt.cons partextraP590k18h18_17 (ChainAt.cons partextraP590k18h18_18 (chainextraP590k18h18_19))))))

private theorem partextraP590k18h18_94 : entry false policyextraP590k18h18 18 18 126206 113915 5 1260443 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_95 : entry false policyextraP590k18h18 18 18 113915 103536 5 1151895 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_96 : entry false policyextraP590k18h18 18 18 103536 94713 5 1048061 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_97 : entry false policyextraP590k18h18 18 18 94713 86992 5 946809 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_98 : entry false policyextraP590k18h18 18 18 86992 79860 5 842919 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_99 : entry false policyextraP590k18h18 18 18 79860 72526 5 724941 148157 1000000 = true := by
  decide +kernel

private theorem partextraP590k18h18_100 : entry false policyextraP590k18h18 18 18 72526 63372 5 551239 148157 1000000 = true := by
  decide +kernel

private theorem chainextraP590k18h18_101 : ChainAt false policyextraP590k18h18 18 18 63372 148157 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 63372) < 148157)

private theorem chainextraP590k18h18_97 : ChainAt false policyextraP590k18h18 18 18 94713 148157 1000000 :=
  ChainAt.cons partextraP590k18h18_97 (ChainAt.cons partextraP590k18h18_98 (ChainAt.cons partextraP590k18h18_99 (ChainAt.cons partextraP590k18h18_100 (chainextraP590k18h18_101))))

private theorem chainextraP590k18h18_9 : ChainAt false policyextraP590k18h18 18 18 126206 0 1000000 :=
  ChainAt.split (mid:=148157) (ChainAt.cons partextraP590k18h18_10 (ChainAt.cons partextraP590k18h18_11 (ChainAt.cons partextraP590k18h18_12 (chainextraP590k18h18_13)))) (ChainAt.cons partextraP590k18h18_94 (ChainAt.cons partextraP590k18h18_95 (ChainAt.cons partextraP590k18h18_96 (chainextraP590k18h18_97))))

private theorem coverextraP590k18h18 : Covers false policyextraP590k18h18 18 18 :=
  ChainAt.cons partextraP590k18h18_0 (ChainAt.cons partextraP590k18h18_1 (ChainAt.cons partextraP590k18h18_2 (ChainAt.cons partextraP590k18h18_3 (ChainAt.cons partextraP590k18h18_4 (ChainAt.cons partextraP590k18h18_5 (ChainAt.cons partextraP590k18h18_6 (ChainAt.cons partextraP590k18h18_7 (ChainAt.cons partextraP590k18h18_8 (chainextraP590k18h18_9)))))))))

theorem rangeextraP590k18h18 : Section false 590 603 18 18 :=
  section_of (k:=18) (H:=18) (N:=590) (M:=603) (p:=10273) (u:=99122) (P:=36851) coverextraP590k18h18 tollextraP590k18h18 gainextraP590k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
