module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k16h16 : Mid.Policy := ⟨575, 603, 29, 16, 10524, 100084, false⟩

private theorem gainextraS575k16h16 : WorstPoint.Gram.checkGain true 16 39172 575 29 = true := by
  decide +kernel

private theorem tollextraS575k16h16 : WorstPoint.crestToll policyextraS575k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k16h16_0 : entry true policyextraS575k16h16 16 16 254000 163368 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_1 : entry true policyextraS575k16h16 16 16 163368 143681 4 1620755 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_2 : entry true policyextraS575k16h16 16 16 143681 132977 4 1520213 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_3 : entry true policyextraS575k16h16 16 16 132977 127080 4 1462643 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_4 : entry true policyextraS575k16h16 16 16 127080 123922 4 1429933 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_5 : entry true policyextraS575k16h16 16 16 123922 115571 4 1412105 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_6 : entry true policyextraS575k16h16 16 16 115571 107760 4 1363831 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_7 : entry true policyextraS575k16h16 16 16 107760 102021 4 1317075 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_8 : entry true policyextraS575k16h16 16 16 102021 97976 4 1281631 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_9 : entry true policyextraS575k16h16 16 16 97976 95339 4 1256047 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_10 : entry true policyextraS575k16h16 16 16 95339 93509 4 1239083 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_11 : entry true policyextraS575k16h16 16 16 93509 92167 4 1227171 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_12 : entry true policyextraS575k16h16 16 16 92167 91269 4 1218363 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_13 : entry true policyextraS575k16h16 16 16 91269 90705 4 1212433 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_14 : entry true policyextraS575k16h16 16 16 90705 90337 4 1208693 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_16 : entry true policyextraS575k16h16 16 16 90337 84491 4 1206247 0 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_17 : entry true policyextraS575k16h16 16 16 84491 81505 4 1166695 0 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_18 : entry true policyextraS575k16h16 16 16 81505 79979 4 1145965 0 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_19 : entry true policyextraS575k16h16 16 16 79979 79188 4 1135225 0 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_20 : entry true policyextraS575k16h16 16 16 79188 78835 4 1129617 0 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_22 : entry true policyextraS575k16h16 16 16 78835 75778 4 1127105 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_23 : entry true policyextraS575k16h16 16 16 75778 73874 5 1105115 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_24 : entry true policyextraS575k16h16 16 16 73874 72719 5 1091193 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_25 : entry true policyextraS575k16h16 16 16 72719 71814 5 1082661 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_26 : entry true policyextraS575k16h16 16 16 71814 71290 5 1075927 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_27 : entry true policyextraS575k16h16 16 16 71290 70895 5 1072009 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_28 : entry true policyextraS575k16h16 16 16 70895 70656 5 1069047 0 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_30 : entry true policyextraS575k16h16 16 16 70656 68664 5 1067249 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_31 : entry true policyextraS575k16h16 16 16 68664 67329 5 1052155 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_32 : entry true policyextraS575k16h16 16 16 67329 66427 5 1041915 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_33 : entry true policyextraS575k16h16 16 16 66427 65745 5 1034939 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_34 : entry true policyextraS575k16h16 16 16 65745 65094 4 794975824606 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_35 : entry true policyextraS575k16h16 16 16 65094 64062 4 797761822302 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_36 : entry true policyextraS575k16h16 16 16 64062 62532 4 802183818602 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_37 : entry true policyextraS575k16h16 16 16 62532 60211 4 808759813014 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_38 : entry true policyextraS575k16h16 16 16 60211 56634 4 818781804298 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_39 : entry true policyextraS575k16h16 16 16 56634 51209 4 834331790246 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_40 : entry true policyextraS575k16h16 16 16 51209 42799 4 858173767350 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_41 : entry true policyextraS575k16h16 16 16 42799 29792 4 895765727282 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_42 : entry true policyextraS575k16h16 16 16 29792 8509 4 694416 0 25105 = true := by
  decide +kernel

private theorem partextraS575k16h16_43 : entry true policyextraS575k16h16 16 16 8509 0 2 372978 0 25105 = true := by
  decide +kernel

private theorem chainextraS575k16h16_41 : ChainAt true policyextraS575k16h16 16 16 42799 0 25105 :=
  ChainAt.cons partextraS575k16h16_41 (ChainAt.cons partextraS575k16h16_42 (ChainAt.endAt partextraS575k16h16_43))

private theorem partextraS575k16h16_44 : entry true policyextraS575k16h16 16 16 70656 69014 5 1019705 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_45 : entry true policyextraS575k16h16 16 16 69014 67859 5 1006003 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_46 : entry true policyextraS575k16h16 16 16 67859 67108 5 996245 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_47 : entry true policyextraS575k16h16 16 16 67108 66578 5 989845 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_48 : entry true policyextraS575k16h16 16 16 66578 66198 5 985303 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_49 : entry true policyextraS575k16h16 16 16 66198 65941 5 982031 25105 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_51 : entry true policyextraS575k16h16 16 16 65941 64292 4 698001677812 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_52 : entry true policyextraS575k16h16 16 16 64292 61762 4 704951670398 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_53 : entry true policyextraS575k16h16 16 16 61762 57841 4 715663658622 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_54 : entry true policyextraS575k16h16 16 16 57841 51820 4 732387639320 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_55 : entry true policyextraS575k16h16 16 16 51820 42496 4 758363606802 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_56 : entry true policyextraS575k16h16 16 16 42496 27678 4 799327547524 25105 37658 = true := by
  decide +kernel

private theorem partextraS575k16h16_57 : entry true policyextraS575k16h16 16 16 27678 3457 4 866421415130 25105 37658 = true := by
  decide +kernel

private theorem chainextraS575k16h16_58 : ChainAt true policyextraS575k16h16 16 16 3457 25105 37658 :=
  ChainAt.close (by decide +kernel : min 37658 (Maple.exteriorCost 3457) < 25105)

private theorem chainextraS575k16h16_55 : ChainAt true policyextraS575k16h16 16 16 51820 25105 37658 :=
  ChainAt.cons partextraS575k16h16_55 (ChainAt.cons partextraS575k16h16_56 (ChainAt.cons partextraS575k16h16_57 (chainextraS575k16h16_58)))

private theorem partextraS575k16h16_59 : entry true policyextraS575k16h16 16 16 65941 64708 5 950791 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_60 : entry true policyextraS575k16h16 16 16 64708 63427 4 655527594922 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_61 : entry true policyextraS575k16h16 16 16 63427 61517 4 660899588296 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_62 : entry true policyextraS575k16h16 16 16 61517 58550 4 668935578118 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_63 : entry true policyextraS575k16h16 16 16 58550 53973 4 681487561558 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_64 : entry true policyextraS575k16h16 16 16 53973 46889 4 701015533974 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_65 : entry true policyextraS575k16h16 16 16 46889 35760 4 731649485230 37658 50211 = true := by
  decide +kernel

private theorem partextraS575k16h16_66 : entry true policyextraS575k16h16 16 16 35760 17745 4 780839386052 37658 50211 = true := by
  decide +kernel

private theorem chainextraS575k16h16_67 : ChainAt true policyextraS575k16h16 16 16 17745 37658 50211 :=
  ChainAt.close (by decide +kernel : min 50211 (Maple.exteriorCost 17745) < 37658)

private theorem chainextraS575k16h16_63 : ChainAt true policyextraS575k16h16 16 16 58550 37658 50211 :=
  ChainAt.cons partextraS575k16h16_63 (ChainAt.cons partextraS575k16h16_64 (ChainAt.cons partextraS575k16h16_65 (ChainAt.cons partextraS575k16h16_66 (chainextraS575k16h16_67))))

private theorem chainextraS575k16h16_50 : ChainAt true policyextraS575k16h16 16 16 65941 25105 50211 :=
  ChainAt.split (mid:=37658) (ChainAt.cons partextraS575k16h16_51 (ChainAt.cons partextraS575k16h16_52 (ChainAt.cons partextraS575k16h16_53 (ChainAt.cons partextraS575k16h16_54 (chainextraS575k16h16_55))))) (ChainAt.cons partextraS575k16h16_59 (ChainAt.cons partextraS575k16h16_60 (ChainAt.cons partextraS575k16h16_61 (ChainAt.cons partextraS575k16h16_62 (chainextraS575k16h16_63)))))

private theorem chainextraS575k16h16_29 : ChainAt true policyextraS575k16h16 16 16 70656 0 50211 :=
  ChainAt.split (mid:=25105) (ChainAt.cons partextraS575k16h16_30 (ChainAt.cons partextraS575k16h16_31 (ChainAt.cons partextraS575k16h16_32 (ChainAt.cons partextraS575k16h16_33 (ChainAt.cons partextraS575k16h16_34 (ChainAt.cons partextraS575k16h16_35 (ChainAt.cons partextraS575k16h16_36 (ChainAt.cons partextraS575k16h16_37 (ChainAt.cons partextraS575k16h16_38 (ChainAt.cons partextraS575k16h16_39 (ChainAt.cons partextraS575k16h16_40 (chainextraS575k16h16_41)))))))))))) (ChainAt.cons partextraS575k16h16_44 (ChainAt.cons partextraS575k16h16_45 (ChainAt.cons partextraS575k16h16_46 (ChainAt.cons partextraS575k16h16_47 (ChainAt.cons partextraS575k16h16_48 (ChainAt.cons partextraS575k16h16_49 (chainextraS575k16h16_50)))))))

private theorem chainextraS575k16h16_27 : ChainAt true policyextraS575k16h16 16 16 71290 0 50211 :=
  ChainAt.cons partextraS575k16h16_27 (ChainAt.cons partextraS575k16h16_28 (chainextraS575k16h16_29))

private theorem partextraS575k16h16_68 : entry true policyextraS575k16h16 16 16 78835 76627 5 1037031 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_69 : entry true policyextraS575k16h16 16 16 76627 74985 5 1017895 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_70 : entry true policyextraS575k16h16 16 16 74985 73854 5 1003399 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_71 : entry true policyextraS575k16h16 16 16 73854 73149 5 993277 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_72 : entry true policyextraS575k16h16 16 16 73149 72456 5 986909 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_73 : entry true policyextraS575k16h16 16 16 72456 71973 5 980605 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_74 : entry true policyextraS575k16h16 16 16 71973 71689 5 976183 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_75 : entry true policyextraS575k16h16 16 16 71689 71418 5 973573 50211 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_77 : entry true policyextraS575k16h16 16 16 71418 69505 5 971075 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_78 : entry true policyextraS575k16h16 16 16 69505 68153 5 953233 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_79 : entry true policyextraS575k16h16 16 16 68153 67238 5 940393 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_80 : entry true policyextraS575k16h16 16 16 67238 66543 5 931591 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_81 : entry true policyextraS575k16h16 16 16 66543 66077 5 924841 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_82 : entry true policyextraS575k16h16 16 16 66077 65694 5 920285 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_83 : entry true policyextraS575k16h16 16 16 65694 65438 5 916521 50211 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_85 : entry true policyextraS575k16h16 16 16 65438 64191 5 913995 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_86 : entry true policyextraS575k16h16 16 16 64191 63250 5 901577 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_87 : entry true policyextraS575k16h16 16 16 63250 62207 4 614213506288 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_88 : entry true policyextraS575k16h16 16 16 62207 60612 4 618567499976 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_89 : entry true policyextraS575k16h16 16 16 60612 58118 4 625245490054 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_90 : entry true policyextraS575k16h16 16 16 58118 54308 4 635733473834 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_91 : entry true policyextraS575k16h16 16 16 54308 48389 4 651869447178 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_92 : entry true policyextraS575k16h16 16 16 48389 39151 4 677215400200 50211 62763 = true := by
  decide +kernel

private theorem partextraS575k16h16_93 : entry true policyextraS575k16h16 16 16 39151 24191 4 717481306478 50211 62763 = true := by
  decide +kernel

private theorem chainextraS575k16h16_94 : ChainAt true policyextraS575k16h16 16 16 24191 50211 62763 :=
  ChainAt.close (by decide +kernel : min 62763 (Maple.exteriorCost 24191) < 50211)

private theorem chainextraS575k16h16_87 : ChainAt true policyextraS575k16h16 16 16 63250 50211 62763 :=
  ChainAt.cons partextraS575k16h16_87 (ChainAt.cons partextraS575k16h16_88 (ChainAt.cons partextraS575k16h16_89 (ChainAt.cons partextraS575k16h16_90 (ChainAt.cons partextraS575k16h16_91 (ChainAt.cons partextraS575k16h16_92 (ChainAt.cons partextraS575k16h16_93 (chainextraS575k16h16_94)))))))

private theorem partextraS575k16h16_95 : entry true policyextraS575k16h16 16 16 65438 63887 5 878301 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_96 : entry true policyextraS575k16h16 16 16 63887 62708 5 861543 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_97 : entry true policyextraS575k16h16 16 16 62708 61834 5 848541 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_98 : entry true policyextraS575k16h16 16 16 61834 60859 4 572945411694 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_99 : entry true policyextraS575k16h16 16 16 60859 59363 4 576999404664 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_100 : entry true policyextraS575k16h16 16 16 59363 57124 4 583235393540 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_101 : entry true policyextraS575k16h16 16 16 57124 53670 4 592605376070 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_102 : entry true policyextraS575k16h16 16 16 53670 48257 4 607153346902 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_103 : entry true policyextraS575k16h16 16 16 48257 39722 4 630179294274 62763 75316 = true := by
  decide +kernel

private theorem partextraS575k16h16_104 : entry true policyextraS575k16h16 16 16 39722 25528 4 667073182870 62763 75316 = true := by
  decide +kernel

private theorem chainextraS575k16h16_105 : ChainAt true policyextraS575k16h16 16 16 25528 62763 75316 :=
  ChainAt.close (by decide +kernel : min 75316 (Maple.exteriorCost 25528) < 62763)

private theorem chainextraS575k16h16_97 : ChainAt true policyextraS575k16h16 16 16 62708 62763 75316 :=
  ChainAt.cons partextraS575k16h16_97 (ChainAt.cons partextraS575k16h16_98 (ChainAt.cons partextraS575k16h16_99 (ChainAt.cons partextraS575k16h16_100 (ChainAt.cons partextraS575k16h16_101 (ChainAt.cons partextraS575k16h16_102 (ChainAt.cons partextraS575k16h16_103 (ChainAt.cons partextraS575k16h16_104 (chainextraS575k16h16_105))))))))

private theorem chainextraS575k16h16_84 : ChainAt true policyextraS575k16h16 16 16 65438 50211 75316 :=
  ChainAt.split (mid:=62763) (ChainAt.cons partextraS575k16h16_85 (ChainAt.cons partextraS575k16h16_86 (chainextraS575k16h16_87))) (ChainAt.cons partextraS575k16h16_95 (ChainAt.cons partextraS575k16h16_96 (chainextraS575k16h16_97)))

private theorem partextraS575k16h16_106 : entry true policyextraS575k16h16 16 16 71418 69077 5 904867 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_107 : entry true policyextraS575k16h16 16 16 69077 67341 5 879475 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_108 : entry true policyextraS575k16h16 16 16 67341 65965 5 860055 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_109 : entry true policyextraS575k16h16 16 16 65965 64901 5 844273 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_110 : entry true policyextraS575k16h16 16 16 64901 64043 5 831817 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_111 : entry true policyextraS575k16h16 16 16 64043 63361 5 821605 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_112 : entry true policyextraS575k16h16 16 16 63361 62843 5 813373 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_113 : entry true policyextraS575k16h16 16 16 62843 62444 5 807053 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_114 : entry true policyextraS575k16h16 16 16 62444 62127 5 802141 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_115 : entry true policyextraS575k16h16 16 16 62127 61880 5 798213 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_116 : entry true policyextraS575k16h16 16 16 61880 61505 5 795135 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_117 : entry true policyextraS575k16h16 16 16 61505 61242 5 790435 75316 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_119 : entry true policyextraS575k16h16 16 16 61242 60056 5 787117 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_120 : entry true policyextraS575k16h16 16 16 60056 58876 4 533383305314 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_121 : entry true policyextraS575k16h16 16 16 58876 57067 4 538275294720 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_122 : entry true policyextraS575k16h16 16 16 57067 54258 4 545797277694 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_123 : entry true policyextraS575k16h16 16 16 54258 49742 4 557537249096 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_124 : entry true policyextraS575k16h16 16 16 49742 42499 4 576563195990 75316 87869 = true := by
  decide +kernel

private theorem partextraS575k16h16_125 : entry true policyextraS575k16h16 16 16 42499 29958 4 471092 75316 87869 = true := by
  decide +kernel

private theorem chainextraS575k16h16_126 : ChainAt true policyextraS575k16h16 16 16 29958 75316 87869 :=
  ChainAt.close (by decide +kernel : min 87869 (Maple.exteriorCost 29958) < 75316)

private theorem partextraS575k16h16_127 : entry true policyextraS575k16h16 16 16 61242 59142 5 734541 87869 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_128 : entry true policyextraS575k16h16 16 16 59142 57323 5 703385 87869 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_129 : entry true policyextraS575k16h16 16 16 57323 55094 4 497965172778 87869 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_130 : entry true policyextraS575k16h16 16 16 55094 51443 4 507205144584 87869 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_131 : entry true policyextraS575k16h16 16 16 51443 45418 4 522439090790 87869 100422 = true := by
  decide +kernel

private theorem partextraS575k16h16_132 : entry true policyextraS575k16h16 16 16 45418 33042 4 547842961290 87869 100422 = true := by
  decide +kernel

private theorem chainextraS575k16h16_133 : ChainAt true policyextraS575k16h16 16 16 33042 87869 100422 :=
  ChainAt.close (by decide +kernel : min 100422 (Maple.exteriorCost 33042) < 87869)

private theorem chainextraS575k16h16_118 : ChainAt true policyextraS575k16h16 16 16 61242 75316 100422 :=
  ChainAt.split (mid:=87869) (ChainAt.cons partextraS575k16h16_119 (ChainAt.cons partextraS575k16h16_120 (ChainAt.cons partextraS575k16h16_121 (ChainAt.cons partextraS575k16h16_122 (ChainAt.cons partextraS575k16h16_123 (ChainAt.cons partextraS575k16h16_124 (ChainAt.cons partextraS575k16h16_125 (chainextraS575k16h16_126)))))))) (ChainAt.cons partextraS575k16h16_127 (ChainAt.cons partextraS575k16h16_128 (ChainAt.cons partextraS575k16h16_129 (ChainAt.cons partextraS575k16h16_130 (ChainAt.cons partextraS575k16h16_131 (ChainAt.cons partextraS575k16h16_132 (chainextraS575k16h16_133)))))))

private theorem chainextraS575k16h16_116 : ChainAt true policyextraS575k16h16 16 16 61880 75316 100422 :=
  ChainAt.cons partextraS575k16h16_116 (ChainAt.cons partextraS575k16h16_117 (chainextraS575k16h16_118))

private theorem chainextraS575k16h16_76 : ChainAt true policyextraS575k16h16 16 16 71418 50211 100422 :=
  ChainAt.split (mid:=75316) (ChainAt.cons partextraS575k16h16_77 (ChainAt.cons partextraS575k16h16_78 (ChainAt.cons partextraS575k16h16_79 (ChainAt.cons partextraS575k16h16_80 (ChainAt.cons partextraS575k16h16_81 (ChainAt.cons partextraS575k16h16_82 (ChainAt.cons partextraS575k16h16_83 (chainextraS575k16h16_84)))))))) (ChainAt.cons partextraS575k16h16_106 (ChainAt.cons partextraS575k16h16_107 (ChainAt.cons partextraS575k16h16_108 (ChainAt.cons partextraS575k16h16_109 (ChainAt.cons partextraS575k16h16_110 (ChainAt.cons partextraS575k16h16_111 (ChainAt.cons partextraS575k16h16_112 (ChainAt.cons partextraS575k16h16_113 (ChainAt.cons partextraS575k16h16_114 (ChainAt.cons partextraS575k16h16_115 (chainextraS575k16h16_116)))))))))))

private theorem chainextraS575k16h16_73 : ChainAt true policyextraS575k16h16 16 16 72456 50211 100422 :=
  ChainAt.cons partextraS575k16h16_73 (ChainAt.cons partextraS575k16h16_74 (ChainAt.cons partextraS575k16h16_75 (chainextraS575k16h16_76)))

private theorem chainextraS575k16h16_21 : ChainAt true policyextraS575k16h16 16 16 78835 0 100422 :=
  ChainAt.split (mid:=50211) (ChainAt.cons partextraS575k16h16_22 (ChainAt.cons partextraS575k16h16_23 (ChainAt.cons partextraS575k16h16_24 (ChainAt.cons partextraS575k16h16_25 (ChainAt.cons partextraS575k16h16_26 (chainextraS575k16h16_27)))))) (ChainAt.cons partextraS575k16h16_68 (ChainAt.cons partextraS575k16h16_69 (ChainAt.cons partextraS575k16h16_70 (ChainAt.cons partextraS575k16h16_71 (ChainAt.cons partextraS575k16h16_72 (chainextraS575k16h16_73))))))

private theorem partextraS575k16h16_134 : entry true policyextraS575k16h16 16 16 90337 86310 4 1030893 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_135 : entry true policyextraS575k16h16 16 16 86310 83405 4 990927 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_136 : entry true policyextraS575k16h16 16 16 83405 81325 4 960785 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_137 : entry true policyextraS575k16h16 16 16 81325 79384 5 938441 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_138 : entry true policyextraS575k16h16 16 16 79384 77600 5 916959 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_139 : entry true policyextraS575k16h16 16 16 77600 75868 5 896627 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_140 : entry true policyextraS575k16h16 16 16 75868 74171 5 876299 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_141 : entry true policyextraS575k16h16 16 16 74171 72672 5 855767 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_142 : entry true policyextraS575k16h16 16 16 72672 71053 5 837075 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_143 : entry true policyextraS575k16h16 16 16 71053 69477 5 816247 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_144 : entry true policyextraS575k16h16 16 16 69477 67925 5 795265 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_145 : entry true policyextraS575k16h16 16 16 67925 66334 5 773847 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_146 : entry true policyextraS575k16h16 16 16 66334 64638 5 751021 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_147 : entry true policyextraS575k16h16 16 16 64638 62772 5 725587 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_148 : entry true policyextraS575k16h16 16 16 62772 60859 5 696083 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_149 : entry true policyextraS575k16h16 16 16 60859 58616 5 663873 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_150 : entry true policyextraS575k16h16 16 16 58616 56058 5 622959 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_151 : entry true policyextraS575k16h16 16 16 56058 52748 5 570757 100422 1000000 = true := by
  decide +kernel

private theorem partextraS575k16h16_152 : entry true policyextraS575k16h16 16 16 52748 46689 4 470356959684 100422 1000000 = true := by
  decide +kernel

private theorem chainextraS575k16h16_153 : ChainAt true policyextraS575k16h16 16 16 46689 100422 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 46689) < 100422)

private theorem chainextraS575k16h16_145 : ChainAt true policyextraS575k16h16 16 16 67925 100422 1000000 :=
  ChainAt.cons partextraS575k16h16_145 (ChainAt.cons partextraS575k16h16_146 (ChainAt.cons partextraS575k16h16_147 (ChainAt.cons partextraS575k16h16_148 (ChainAt.cons partextraS575k16h16_149 (ChainAt.cons partextraS575k16h16_150 (ChainAt.cons partextraS575k16h16_151 (ChainAt.cons partextraS575k16h16_152 (chainextraS575k16h16_153))))))))

private theorem chainextraS575k16h16_15 : ChainAt true policyextraS575k16h16 16 16 90337 0 1000000 :=
  ChainAt.split (mid:=100422) (ChainAt.cons partextraS575k16h16_16 (ChainAt.cons partextraS575k16h16_17 (ChainAt.cons partextraS575k16h16_18 (ChainAt.cons partextraS575k16h16_19 (ChainAt.cons partextraS575k16h16_20 (chainextraS575k16h16_21)))))) (ChainAt.cons partextraS575k16h16_134 (ChainAt.cons partextraS575k16h16_135 (ChainAt.cons partextraS575k16h16_136 (ChainAt.cons partextraS575k16h16_137 (ChainAt.cons partextraS575k16h16_138 (ChainAt.cons partextraS575k16h16_139 (ChainAt.cons partextraS575k16h16_140 (ChainAt.cons partextraS575k16h16_141 (ChainAt.cons partextraS575k16h16_142 (ChainAt.cons partextraS575k16h16_143 (ChainAt.cons partextraS575k16h16_144 (chainextraS575k16h16_145))))))))))))

private theorem chainextraS575k16h16_13 : ChainAt true policyextraS575k16h16 16 16 91269 0 1000000 :=
  ChainAt.cons partextraS575k16h16_13 (ChainAt.cons partextraS575k16h16_14 (chainextraS575k16h16_15))

private theorem coverextraS575k16h16 : Covers true policyextraS575k16h16 16 16 :=
  ChainAt.cons partextraS575k16h16_0 (ChainAt.cons partextraS575k16h16_1 (ChainAt.cons partextraS575k16h16_2 (ChainAt.cons partextraS575k16h16_3 (ChainAt.cons partextraS575k16h16_4 (ChainAt.cons partextraS575k16h16_5 (ChainAt.cons partextraS575k16h16_6 (ChainAt.cons partextraS575k16h16_7 (ChainAt.cons partextraS575k16h16_8 (ChainAt.cons partextraS575k16h16_9 (ChainAt.cons partextraS575k16h16_10 (ChainAt.cons partextraS575k16h16_11 (ChainAt.cons partextraS575k16h16_12 (chainextraS575k16h16_13)))))))))))))

theorem rangeextraS575k16h16 : Section true 575 603 16 16 :=
  section_of (k:=16) (H:=16) (N:=575) (M:=603) (p:=10524) (u:=100084) (P:=39172) coverextraS575k16h16 tollextraS575k16h16 gainextraS575k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
