module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k15h15 : Mid.Policy := ⟨575, 603, 29, 15, 10052, 98914, false⟩

private theorem gainextraS575k15h15 : WorstPoint.Gram.checkGain true 15 36350 575 29 = true := by
  decide +kernel

private theorem tollextraS575k15h15 : WorstPoint.crestToll policyextraS575k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k15h15_0 : entry true policyextraS575k15h15 15 15 254000 158742 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_1 : entry true policyextraS575k15h15 15 15 158742 137218 3 1597699 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_2 : entry true policyextraS575k15h15 15 15 137218 126028 4 1485719 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_3 : entry true policyextraS575k15h15 15 15 126028 119328 4 1424019 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_4 : entry true policyextraS575k15h15 15 15 119328 106644 4 1385757 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_5 : entry true policyextraS575k15h15 15 15 106644 95897 4 1310257 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_6 : entry true policyextraS575k15h15 15 15 95897 87988 4 1242691 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_7 : entry true policyextraS575k15h15 15 15 87988 82095 4 1190513 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_8 : entry true policyextraS575k15h15 15 15 82095 78013 4 1150091 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_9 : entry true policyextraS575k15h15 15 15 78013 75230 4 1121235 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_10 : entry true policyextraS575k15h15 15 15 75230 73178 4 1101125 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_11 : entry true policyextraS575k15h15 15 15 73178 71743 4 1086059 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_12 : entry true policyextraS575k15h15 15 15 71743 70804 4 1075397 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_13 : entry true policyextraS575k15h15 15 15 70804 70161 4 1068363 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_14 : entry true policyextraS575k15h15 15 15 70161 69717 4 1063519 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_15 : entry true policyextraS575k15h15 15 15 69717 69369 4 1060161 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_16 : entry true policyextraS575k15h15 15 15 69369 69093 4 1057521 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_18 : entry true policyextraS575k15h15 15 15 69093 64411 4 1055423 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_19 : entry true policyextraS575k15h15 15 15 64411 61716 4 1019175 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_20 : entry true policyextraS575k15h15 15 15 61716 60190 4 997711 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_21 : entry true policyextraS575k15h15 15 15 60190 59395 4 985349 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_22 : entry true policyextraS575k15h15 15 15 59395 58866 4 978845 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_23 : entry true policyextraS575k15h15 15 15 58866 58583 4 974495 0 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_25 : entry true policyextraS575k15h15 15 15 58583 56126 4 972159 0 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_26 : entry true policyextraS575k15h15 15 15 56126 54694 4 951639 0 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_27 : entry true policyextraS575k15h15 15 15 54694 53893 4 939471 0 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_28 : entry true policyextraS575k15h15 15 15 53893 53379 4 932597 0 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_29 : entry true policyextraS575k15h15 15 15 53379 53095 4 928157 0 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_31 : entry true policyextraS575k15h15 15 15 53095 51555 5 925697 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_32 : entry true policyextraS575k15h15 15 15 51555 50497 5 912231 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_33 : entry true policyextraS575k15h15 15 15 50497 49580 5 902863 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_34 : entry true policyextraS575k15h15 15 15 49580 48819 5 894665 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_35 : entry true policyextraS575k15h15 15 15 48819 48233 5 887803 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_36 : entry true policyextraS575k15h15 15 15 48233 47780 4 879819762300 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_37 : entry true policyextraS575k15h15 15 15 47780 47001 4 881847760192 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_38 : entry true policyextraS575k15h15 15 15 47001 45630 4 885343756532 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_39 : entry true policyextraS575k15h15 15 15 45630 43248 4 891511749958 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_40 : entry true policyextraS575k15h15 15 15 43248 39121 4 902279738126 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_41 : entry true policyextraS575k15h15 15 15 39121 31975 4 921091716252 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_42 : entry true policyextraS575k15h15 15 15 31975 19339 4 954155673418 0 18667 = true := by
  decide +kernel

private theorem partextraS575k15h15_43 : entry true policyextraS575k15h15 15 15 19339 0 3 560260 0 18667 = true := by
  decide +kernel

private theorem chainextraS575k15h15_41 : ChainAt true policyextraS575k15h15 15 15 39121 0 18667 :=
  ChainAt.cons partextraS575k15h15_41 (ChainAt.cons partextraS575k15h15_42 (ChainAt.endAt partextraS575k15h15_43))

private theorem partextraS575k15h15_44 : entry true policyextraS575k15h15 15 15 53095 51558 5 878939 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_45 : entry true policyextraS575k15h15 15 15 51558 50462 5 864127 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_46 : entry true policyextraS575k15h15 15 15 50462 49517 5 853401 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_47 : entry true policyextraS575k15h15 15 15 49517 48730 5 844037 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_48 : entry true policyextraS575k15h15 15 15 48730 48108 5 836155 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_49 : entry true policyextraS575k15h15 15 15 48108 47612 5 829869 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_50 : entry true policyextraS575k15h15 15 15 47612 47211 5 824821 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_51 : entry true policyextraS575k15h15 15 15 47211 46718 4 811713632428 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_52 : entry true policyextraS575k15h15 15 15 46718 45885 4 813899629536 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_53 : entry true policyextraS575k15h15 15 15 45885 44446 4 817599624582 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_54 : entry true policyextraS575k15h15 15 15 44446 41997 4 824009615806 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_55 : entry true policyextraS575k15h15 15 15 41997 37704 4 834969600188 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_56 : entry true policyextraS575k15h15 15 15 37704 30126 4 854349570458 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_57 : entry true policyextraS575k15h15 15 15 30126 16453 4 889087508412 18667 37334 = true := by
  decide +kernel

private theorem partextraS575k15h15_58 : entry true policyextraS575k15h15 15 15 16453 0 2 380902 18667 37334 = true := by
  decide +kernel

private theorem chainextraS575k15h15_54 : ChainAt true policyextraS575k15h15 15 15 44446 18667 37334 :=
  ChainAt.cons partextraS575k15h15_54 (ChainAt.cons partextraS575k15h15_55 (ChainAt.cons partextraS575k15h15_56 (ChainAt.cons partextraS575k15h15_57 (ChainAt.endAt partextraS575k15h15_58))))

private theorem chainextraS575k15h15_30 : ChainAt true policyextraS575k15h15 15 15 53095 0 37334 :=
  ChainAt.split (mid:=18667) (ChainAt.cons partextraS575k15h15_31 (ChainAt.cons partextraS575k15h15_32 (ChainAt.cons partextraS575k15h15_33 (ChainAt.cons partextraS575k15h15_34 (ChainAt.cons partextraS575k15h15_35 (ChainAt.cons partextraS575k15h15_36 (ChainAt.cons partextraS575k15h15_37 (ChainAt.cons partextraS575k15h15_38 (ChainAt.cons partextraS575k15h15_39 (ChainAt.cons partextraS575k15h15_40 (chainextraS575k15h15_41))))))))))) (ChainAt.cons partextraS575k15h15_44 (ChainAt.cons partextraS575k15h15_45 (ChainAt.cons partextraS575k15h15_46 (ChainAt.cons partextraS575k15h15_47 (ChainAt.cons partextraS575k15h15_48 (ChainAt.cons partextraS575k15h15_49 (ChainAt.cons partextraS575k15h15_50 (ChainAt.cons partextraS575k15h15_51 (ChainAt.cons partextraS575k15h15_52 (ChainAt.cons partextraS575k15h15_53 (chainextraS575k15h15_54)))))))))))

private theorem chainextraS575k15h15_27 : ChainAt true policyextraS575k15h15 15 15 54694 0 37334 :=
  ChainAt.cons partextraS575k15h15_27 (ChainAt.cons partextraS575k15h15_28 (ChainAt.cons partextraS575k15h15_29 (chainextraS575k15h15_30)))

private theorem partextraS575k15h15_59 : entry true policyextraS575k15h15 15 15 58583 56586 4 881311 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_60 : entry true policyextraS575k15h15 15 15 56586 55403 4 861153 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_61 : entry true policyextraS575k15h15 15 15 55403 54623 4 848963 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_62 : entry true policyextraS575k15h15 15 15 54623 53877 5 840819 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_63 : entry true policyextraS575k15h15 15 15 53877 53317 5 832949 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_64 : entry true policyextraS575k15h15 15 15 53317 52868 5 826985 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_65 : entry true policyextraS575k15h15 15 15 52868 52501 5 822169 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_66 : entry true policyextraS575k15h15 15 15 52501 52242 5 818209 37334 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_68 : entry true policyextraS575k15h15 15 15 52242 50574 5 815403 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_69 : entry true policyextraS575k15h15 15 15 50574 49135 5 797063 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_70 : entry true policyextraS575k15h15 15 15 49135 47907 5 780855 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_71 : entry true policyextraS575k15h15 15 15 47907 46939 5 766721 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_72 : entry true policyextraS575k15h15 15 15 46939 46054 5 755373 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_73 : entry true policyextraS575k15h15 15 15 46054 45228 4 744805489632 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_74 : entry true policyextraS575k15h15 15 15 45228 43801 4 748435483268 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_75 : entry true policyextraS575k15h15 15 15 43801 41250 4 754723471920 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_76 : entry true policyextraS575k15h15 15 15 41250 36825 4 766019450412 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_77 : entry true policyextraS575k15h15 15 15 36825 28915 4 785781408602 37334 56001 = true := by
  decide +kernel

private theorem partextraS575k15h15_78 : entry true policyextraS575k15h15 15 15 28915 12535 4 490426 37334 56001 = true := by
  decide +kernel

private theorem chainextraS575k15h15_79 : ChainAt true policyextraS575k15h15 15 15 12535 37334 56001 :=
  ChainAt.close (by decide +kernel : min 56001 (Maple.exteriorCost 12535) < 37334)

private theorem chainextraS575k15h15_75 : ChainAt true policyextraS575k15h15 15 15 43801 37334 56001 :=
  ChainAt.cons partextraS575k15h15_75 (ChainAt.cons partextraS575k15h15_76 (ChainAt.cons partextraS575k15h15_77 (ChainAt.cons partextraS575k15h15_78 (chainextraS575k15h15_79))))

private theorem partextraS575k15h15_80 : entry true policyextraS575k15h15 15 15 52242 49751 5 748783 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_81 : entry true policyextraS575k15h15 15 15 49751 47440 5 716465 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_82 : entry true policyextraS575k15h15 15 15 47440 45323 5 684841 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_83 : entry true policyextraS575k15h15 15 15 45323 43312 5 654245 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_84 : entry true policyextraS575k15h15 15 15 43312 40422 4 685389308864 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_85 : entry true policyextraS575k15h15 15 15 40422 35201 4 698055273718 56001 74669 = true := by
  decide +kernel

private theorem partextraS575k15h15_86 : entry true policyextraS575k15h15 15 15 35201 23838 4 473428 56001 74669 = true := by
  decide +kernel

private theorem chainextraS575k15h15_87 : ChainAt true policyextraS575k15h15 15 15 23838 56001 74669 :=
  ChainAt.close (by decide +kernel : min 74669 (Maple.exteriorCost 23838) < 56001)

private theorem chainextraS575k15h15_67 : ChainAt true policyextraS575k15h15 15 15 52242 37334 74669 :=
  ChainAt.split (mid:=56001) (ChainAt.cons partextraS575k15h15_68 (ChainAt.cons partextraS575k15h15_69 (ChainAt.cons partextraS575k15h15_70 (ChainAt.cons partextraS575k15h15_71 (ChainAt.cons partextraS575k15h15_72 (ChainAt.cons partextraS575k15h15_73 (ChainAt.cons partextraS575k15h15_74 (chainextraS575k15h15_75)))))))) (ChainAt.cons partextraS575k15h15_80 (ChainAt.cons partextraS575k15h15_81 (ChainAt.cons partextraS575k15h15_82 (ChainAt.cons partextraS575k15h15_83 (ChainAt.cons partextraS575k15h15_84 (ChainAt.cons partextraS575k15h15_85 (ChainAt.cons partextraS575k15h15_86 (chainextraS575k15h15_87))))))))

private theorem chainextraS575k15h15_61 : ChainAt true policyextraS575k15h15 15 15 55403 37334 74669 :=
  ChainAt.cons partextraS575k15h15_61 (ChainAt.cons partextraS575k15h15_62 (ChainAt.cons partextraS575k15h15_63 (ChainAt.cons partextraS575k15h15_64 (ChainAt.cons partextraS575k15h15_65 (ChainAt.cons partextraS575k15h15_66 (chainextraS575k15h15_67))))))

private theorem chainextraS575k15h15_24 : ChainAt true policyextraS575k15h15 15 15 58583 0 74669 :=
  ChainAt.split (mid:=37334) (ChainAt.cons partextraS575k15h15_25 (ChainAt.cons partextraS575k15h15_26 (chainextraS575k15h15_27))) (ChainAt.cons partextraS575k15h15_59 (ChainAt.cons partextraS575k15h15_60 (chainextraS575k15h15_61)))

private theorem partextraS575k15h15_88 : entry true policyextraS575k15h15 15 15 69093 65051 4 881651 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_89 : entry true policyextraS575k15h15 15 15 65051 61896 4 835811 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_90 : entry true policyextraS575k15h15 15 15 61896 59314 4 797767 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_91 : entry true policyextraS575k15h15 15 15 59314 57244 4 764875 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_92 : entry true policyextraS575k15h15 15 15 57244 55016 5 737167 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_93 : entry true policyextraS575k15h15 15 15 55016 52569 5 705795 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_94 : entry true policyextraS575k15h15 15 15 52569 49749 5 669145 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_95 : entry true policyextraS575k15h15 15 15 49749 46420 5 623375 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_96 : entry true policyextraS575k15h15 15 15 46420 42241 5 562815 74669 1000000 = true := by
  decide +kernel

private theorem partextraS575k15h15_97 : entry true policyextraS575k15h15 15 15 42241 35925 4 619193090030 74669 1000000 = true := by
  decide +kernel

private theorem chainextraS575k15h15_98 : ChainAt true policyextraS575k15h15 15 15 35925 74669 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35925) < 74669)

private theorem chainextraS575k15h15_97 : ChainAt true policyextraS575k15h15 15 15 42241 74669 1000000 :=
  ChainAt.cons partextraS575k15h15_97 (chainextraS575k15h15_98)

private theorem chainextraS575k15h15_17 : ChainAt true policyextraS575k15h15 15 15 69093 0 1000000 :=
  ChainAt.split (mid:=74669) (ChainAt.cons partextraS575k15h15_18 (ChainAt.cons partextraS575k15h15_19 (ChainAt.cons partextraS575k15h15_20 (ChainAt.cons partextraS575k15h15_21 (ChainAt.cons partextraS575k15h15_22 (ChainAt.cons partextraS575k15h15_23 (chainextraS575k15h15_24))))))) (ChainAt.cons partextraS575k15h15_88 (ChainAt.cons partextraS575k15h15_89 (ChainAt.cons partextraS575k15h15_90 (ChainAt.cons partextraS575k15h15_91 (ChainAt.cons partextraS575k15h15_92 (ChainAt.cons partextraS575k15h15_93 (ChainAt.cons partextraS575k15h15_94 (ChainAt.cons partextraS575k15h15_95 (ChainAt.cons partextraS575k15h15_96 (chainextraS575k15h15_97))))))))))

private theorem chainextraS575k15h15_13 : ChainAt true policyextraS575k15h15 15 15 70804 0 1000000 :=
  ChainAt.cons partextraS575k15h15_13 (ChainAt.cons partextraS575k15h15_14 (ChainAt.cons partextraS575k15h15_15 (ChainAt.cons partextraS575k15h15_16 (chainextraS575k15h15_17))))

private theorem coverextraS575k15h15 : Covers true policyextraS575k15h15 15 15 :=
  ChainAt.cons partextraS575k15h15_0 (ChainAt.cons partextraS575k15h15_1 (ChainAt.cons partextraS575k15h15_2 (ChainAt.cons partextraS575k15h15_3 (ChainAt.cons partextraS575k15h15_4 (ChainAt.cons partextraS575k15h15_5 (ChainAt.cons partextraS575k15h15_6 (ChainAt.cons partextraS575k15h15_7 (ChainAt.cons partextraS575k15h15_8 (ChainAt.cons partextraS575k15h15_9 (ChainAt.cons partextraS575k15h15_10 (ChainAt.cons partextraS575k15h15_11 (ChainAt.cons partextraS575k15h15_12 (chainextraS575k15h15_13)))))))))))))

theorem rangeextraS575k15h15 : Section true 575 603 15 15 :=
  section_of (k:=15) (H:=15) (N:=575) (M:=603) (p:=10052) (u:=98914) (P:=36350) coverextraS575k15h15 tollextraS575k15h15 gainextraS575k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
