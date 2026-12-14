module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 583 to 589, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL583k17h17 : Mid.Policy := ⟨583, 589, 29, 17, 10041, 102302, false⟩

private theorem gainextraL583k17h17 : WorstPoint.Gram.checkGain true 16 39859 583 7 = true := by
  decide +kernel

private theorem tollextraL583k17h17 : WorstPoint.crestToll policyextraL583k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL583k17h17_0 : entry false policyextraL583k17h17 17 17 254000 161066 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_1 : entry false policyextraL583k17h17 17 17 161066 142132 4 1609323 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_2 : entry false policyextraL583k17h17 17 17 142132 132248 4 1512017 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_3 : entry false policyextraL583k17h17 17 17 132248 127062 4 1458639 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_4 : entry false policyextraL583k17h17 17 17 127062 124033 4 1429833 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_5 : entry false policyextraL583k17h17 17 17 124033 116303 4 1412735 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_6 : entry false policyextraL583k17h17 17 17 116303 109306 4 1368131 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_7 : entry false policyextraL583k17h17 17 17 109306 104266 4 1326461 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_8 : entry false policyextraL583k17h17 17 17 104266 100771 4 1295611 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_9 : entry false policyextraL583k17h17 17 17 100771 98582 4 1273779 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_10 : entry false policyextraL583k17h17 17 17 98582 97078 4 1259913 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_11 : entry false policyextraL583k17h17 17 17 97078 96126 4 1250295 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_12 : entry false policyextraL583k17h17 17 17 96126 95437 4 1244169 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_13 : entry false policyextraL583k17h17 17 17 95437 94814 4 1239717 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_14 : entry false policyextraL583k17h17 17 17 94814 94462 4 1235677 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_15 : entry false policyextraL583k17h17 17 17 94462 94230 4 1233389 0 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_17 : entry false policyextraL583k17h17 17 17 94230 88413 4 1231879 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_18 : entry false policyextraL583k17h17 17 17 88413 85523 4 1193375 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_19 : entry false policyextraL583k17h17 17 17 85523 84110 5 1173775 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_20 : entry false policyextraL583k17h17 17 17 84110 83246 5 1164071 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_21 : entry false policyextraL583k17h17 17 17 83246 82672 5 1158097 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_22 : entry false policyextraL583k17h17 17 17 82672 82282 5 1154111 0 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_24 : entry false policyextraL583k17h17 17 17 82282 78814 5 1151395 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_25 : entry false policyextraL583k17h17 17 17 78814 76539 5 1126955 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_26 : entry false policyextraL583k17h17 17 17 76539 75147 5 1110629 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_27 : entry false policyextraL583k17h17 17 17 75147 74270 5 1100521 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_28 : entry false policyextraL583k17h17 17 17 74270 73584 5 1094103 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_29 : entry false policyextraL583k17h17 17 17 73584 73136 5 1089057 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_30 : entry false policyextraL583k17h17 17 17 73136 72900 5 1085749 0 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_32 : entry false policyextraL583k17h17 17 17 72900 69687 4 772783856784 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_33 : entry false policyextraL583k17h17 17 17 69687 64945 4 786405846336 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_34 : entry false policyextraL583k17h17 17 17 64945 57902 4 806689830062 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_35 : entry false policyextraL583k17h17 17 17 57902 47453 4 837233803746 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_36 : entry false policyextraL583k17h17 17 17 47453 31749 4 883511758860 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_37 : entry false policyextraL583k17h17 17 17 31749 7256 4 716730 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_38 : entry false policyextraL583k17h17 17 17 7256 0 2 344730 0 26330 = true := by
  decide +kernel

private theorem partextraL583k17h17_39 : entry false policyextraL583k17h17 17 17 72900 71267 5 1035709 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_40 : entry false policyextraL583k17h17 17 17 71267 69465 4 679125701396 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_41 : entry false policyextraL583k17h17 17 17 69465 66853 4 686659693884 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_42 : entry false policyextraL583k17h17 17 17 66853 63074 4 697633682614 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_43 : entry false policyextraL583k17h17 17 17 63074 57464 4 713621665444 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_44 : entry false policyextraL583k17h17 17 17 57464 49369 4 737611637810 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_45 : entry false policyextraL583k17h17 17 17 49369 37322 4 772781592354 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_46 : entry false policyextraL583k17h17 17 17 37322 18137 4 680588 26330 52661 = true := by
  decide +kernel

private theorem partextraL583k17h17_47 : entry false policyextraL583k17h17 17 17 18137 0 2 343584 26330 52661 = true := by
  decide +kernel

private theorem chainextraL583k17h17_31 : ChainAt false policyextraL583k17h17 17 17 72900 0 52661 :=
  ChainAt.split (mid:=26330) (ChainAt.cons partextraL583k17h17_32 (ChainAt.cons partextraL583k17h17_33 (ChainAt.cons partextraL583k17h17_34 (ChainAt.cons partextraL583k17h17_35 (ChainAt.cons partextraL583k17h17_36 (ChainAt.cons partextraL583k17h17_37 (ChainAt.endAt partextraL583k17h17_38))))))) (ChainAt.cons partextraL583k17h17_39 (ChainAt.cons partextraL583k17h17_40 (ChainAt.cons partextraL583k17h17_41 (ChainAt.cons partextraL583k17h17_42 (ChainAt.cons partextraL583k17h17_43 (ChainAt.cons partextraL583k17h17_44 (ChainAt.cons partextraL583k17h17_45 (ChainAt.cons partextraL583k17h17_46 (ChainAt.endAt partextraL583k17h17_47)))))))))

private theorem chainextraL583k17h17_27 : ChainAt false policyextraL583k17h17 17 17 75147 0 52661 :=
  ChainAt.cons partextraL583k17h17_27 (ChainAt.cons partextraL583k17h17_28 (ChainAt.cons partextraL583k17h17_29 (ChainAt.cons partextraL583k17h17_30 (chainextraL583k17h17_31))))

private theorem partextraL583k17h17_48 : entry false policyextraL583k17h17 17 17 82282 79527 5 1061331 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_49 : entry false policyextraL583k17h17 17 17 79527 77681 5 1037891 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_50 : entry false policyextraL583k17h17 17 17 77681 76386 5 1021849 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_51 : entry false policyextraL583k17h17 17 17 76386 75529 5 1010423 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_52 : entry false policyextraL583k17h17 17 17 75529 74988 5 1002783 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_53 : entry false policyextraL583k17h17 17 17 74988 74608 5 997925 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_54 : entry false policyextraL583k17h17 17 17 74608 74220 5 994497 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_55 : entry false policyextraL583k17h17 17 17 74220 73962 5 990985 52661 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_57 : entry false policyextraL583k17h17 17 17 73962 72054 5 988641 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_58 : entry false policyextraL583k17h17 17 17 72054 70816 5 971107 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_59 : entry false policyextraL583k17h17 17 17 70816 69926 5 959537 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_60 : entry false policyextraL583k17h17 17 17 69926 69321 5 951121 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_61 : entry false policyextraL583k17h17 17 17 69321 68898 4 587833533182 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_62 : entry false policyextraL583k17h17 17 17 68898 68275 4 589579530870 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_63 : entry false policyextraL583k17h17 17 17 68275 67368 4 592155527434 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_64 : entry false policyextraL583k17h17 17 17 67368 66046 4 595909522356 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_65 : entry false policyextraL583k17h17 17 17 66046 64119 4 601397514796 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_66 : entry false policyextraL583k17h17 17 17 64119 61399 4 609421503414 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_67 : entry false policyextraL583k17h17 17 17 61399 57393 4 620807486560 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_68 : entry false policyextraL583k17h17 17 17 57393 51600 4 637703459832 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_69 : entry false policyextraL583k17h17 17 17 51600 42996 4 662403416244 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_70 : entry false policyextraL583k17h17 17 17 42996 28340 4 636334 52661 78992 = true := by
  decide +kernel

private theorem partextraL583k17h17_71 : entry false policyextraL583k17h17 17 17 28340 0 4 317276 52661 78992 = true := by
  decide +kernel

private theorem chainextraL583k17h17_65 : ChainAt false policyextraL583k17h17 17 17 66046 52661 78992 :=
  ChainAt.cons partextraL583k17h17_65 (ChainAt.cons partextraL583k17h17_66 (ChainAt.cons partextraL583k17h17_67 (ChainAt.cons partextraL583k17h17_68 (ChainAt.cons partextraL583k17h17_69 (ChainAt.cons partextraL583k17h17_70 (ChainAt.endAt partextraL583k17h17_71))))))

private theorem partextraL583k17h17_72 : entry false policyextraL583k17h17 17 17 73962 71663 5 921205 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_73 : entry false policyextraL583k17h17 17 17 71663 70042 5 896581 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_74 : entry false policyextraL583k17h17 17 17 70042 68795 5 878711 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_75 : entry false policyextraL583k17h17 17 17 68795 67849 5 864655 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_76 : entry false policyextraL583k17h17 17 17 67849 67133 5 853801 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_77 : entry false policyextraL583k17h17 17 17 67133 66606 5 845471 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_78 : entry false policyextraL583k17h17 17 17 66606 66216 5 839273 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_79 : entry false policyextraL583k17h17 17 17 66216 65809 5 834651 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_80 : entry false policyextraL583k17h17 17 17 65809 65512 5 829793 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_81 : entry false policyextraL583k17h17 17 17 65512 65173 4 505177331402 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_82 : entry false policyextraL583k17h17 17 17 65173 64688 4 506567328696 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_83 : entry false policyextraL583k17h17 17 17 64688 63994 4 508559324784 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_84 : entry false policyextraL583k17h17 17 17 63994 63020 4 511411319094 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_85 : entry false policyextraL583k17h17 17 17 63020 61444 4 515423310924 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_86 : entry false policyextraL583k17h17 17 17 61444 59149 4 521931297206 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_87 : entry false policyextraL583k17h17 17 17 59149 55814 4 531447276018 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_88 : entry false policyextraL583k17h17 17 17 55814 50586 4 696818 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_89 : entry false policyextraL583k17h17 17 17 50586 41100 4 611872 78992 105323 = true := by
  decide +kernel

private theorem partextraL583k17h17_90 : entry false policyextraL583k17h17 17 17 41100 20712 4 607994994974 78992 105323 = true := by
  decide +kernel

private theorem chainextraL583k17h17_91 : ChainAt false policyextraL583k17h17 17 17 20712 78992 105323 :=
  ChainAt.close (by decide +kernel : min 105323 (Maple.exteriorCost 20712) < 78992)

private theorem chainextraL583k17h17_80 : ChainAt false policyextraL583k17h17 17 17 65809 78992 105323 :=
  ChainAt.cons partextraL583k17h17_80 (ChainAt.cons partextraL583k17h17_81 (ChainAt.cons partextraL583k17h17_82 (ChainAt.cons partextraL583k17h17_83 (ChainAt.cons partextraL583k17h17_84 (ChainAt.cons partextraL583k17h17_85 (ChainAt.cons partextraL583k17h17_86 (ChainAt.cons partextraL583k17h17_87 (ChainAt.cons partextraL583k17h17_88 (ChainAt.cons partextraL583k17h17_89 (ChainAt.cons partextraL583k17h17_90 (chainextraL583k17h17_91)))))))))))

private theorem chainextraL583k17h17_56 : ChainAt false policyextraL583k17h17 17 17 73962 52661 105323 :=
  ChainAt.split (mid:=78992) (ChainAt.cons partextraL583k17h17_57 (ChainAt.cons partextraL583k17h17_58 (ChainAt.cons partextraL583k17h17_59 (ChainAt.cons partextraL583k17h17_60 (ChainAt.cons partextraL583k17h17_61 (ChainAt.cons partextraL583k17h17_62 (ChainAt.cons partextraL583k17h17_63 (ChainAt.cons partextraL583k17h17_64 (chainextraL583k17h17_65))))))))) (ChainAt.cons partextraL583k17h17_72 (ChainAt.cons partextraL583k17h17_73 (ChainAt.cons partextraL583k17h17_74 (ChainAt.cons partextraL583k17h17_75 (ChainAt.cons partextraL583k17h17_76 (ChainAt.cons partextraL583k17h17_77 (ChainAt.cons partextraL583k17h17_78 (ChainAt.cons partextraL583k17h17_79 (chainextraL583k17h17_80)))))))))

private theorem chainextraL583k17h17_51 : ChainAt false policyextraL583k17h17 17 17 76386 52661 105323 :=
  ChainAt.cons partextraL583k17h17_51 (ChainAt.cons partextraL583k17h17_52 (ChainAt.cons partextraL583k17h17_53 (ChainAt.cons partextraL583k17h17_54 (ChainAt.cons partextraL583k17h17_55 (chainextraL583k17h17_56)))))

private theorem chainextraL583k17h17_23 : ChainAt false policyextraL583k17h17 17 17 82282 0 105323 :=
  ChainAt.split (mid:=52661) (ChainAt.cons partextraL583k17h17_24 (ChainAt.cons partextraL583k17h17_25 (ChainAt.cons partextraL583k17h17_26 (chainextraL583k17h17_27)))) (ChainAt.cons partextraL583k17h17_48 (ChainAt.cons partextraL583k17h17_49 (ChainAt.cons partextraL583k17h17_50 (chainextraL583k17h17_51))))

private theorem partextraL583k17h17_92 : entry false policyextraL583k17h17 17 17 94230 90404 4 1056947 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_93 : entry false policyextraL583k17h17 17 17 90404 87625 5 1019789 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_94 : entry false policyextraL583k17h17 17 17 87625 85215 5 991685 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_95 : entry false policyextraL583k17h17 17 17 85215 82831 5 966465 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_96 : entry false policyextraL583k17h17 17 17 82831 80627 5 940653 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_97 : entry false policyextraL583k17h17 17 17 80627 78690 5 915947 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_98 : entry false policyextraL583k17h17 17 17 78690 76803 5 893491 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_99 : entry false policyextraL583k17h17 17 17 76803 75139 5 870877 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_100 : entry false policyextraL583k17h17 17 17 75139 73620 5 850267 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_101 : entry false policyextraL583k17h17 17 17 73620 72016 5 830853 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_102 : entry false policyextraL583k17h17 17 17 72016 70499 5 809663 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_103 : entry false policyextraL583k17h17 17 17 70499 68944 5 788905 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_104 : entry false policyextraL583k17h17 17 17 68944 67422 5 766819 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_105 : entry false policyextraL583k17h17 17 17 67422 65852 5 744309 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_106 : entry false policyextraL583k17h17 17 17 65852 64174 5 720039 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_107 : entry false policyextraL583k17h17 17 17 64174 62467 5 692739 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_108 : entry false policyextraL583k17h17 17 17 62467 60529 5 663267 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_109 : entry false policyextraL583k17h17 17 17 60529 57366 4 627262 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_110 : entry false policyextraL583k17h17 17 17 57366 50796 4 441147001688 105323 1000000 = true := by
  decide +kernel

private theorem partextraL583k17h17_111 : entry false policyextraL583k17h17 17 17 50796 34155 4 468364803526 105323 1000000 = true := by
  decide +kernel

private theorem chainextraL583k17h17_112 : ChainAt false policyextraL583k17h17 17 17 34155 105323 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34155) < 105323)

private theorem chainextraL583k17h17_102 : ChainAt false policyextraL583k17h17 17 17 72016 105323 1000000 :=
  ChainAt.cons partextraL583k17h17_102 (ChainAt.cons partextraL583k17h17_103 (ChainAt.cons partextraL583k17h17_104 (ChainAt.cons partextraL583k17h17_105 (ChainAt.cons partextraL583k17h17_106 (ChainAt.cons partextraL583k17h17_107 (ChainAt.cons partextraL583k17h17_108 (ChainAt.cons partextraL583k17h17_109 (ChainAt.cons partextraL583k17h17_110 (ChainAt.cons partextraL583k17h17_111 (chainextraL583k17h17_112))))))))))

private theorem chainextraL583k17h17_16 : ChainAt false policyextraL583k17h17 17 17 94230 0 1000000 :=
  ChainAt.split (mid:=105323) (ChainAt.cons partextraL583k17h17_17 (ChainAt.cons partextraL583k17h17_18 (ChainAt.cons partextraL583k17h17_19 (ChainAt.cons partextraL583k17h17_20 (ChainAt.cons partextraL583k17h17_21 (ChainAt.cons partextraL583k17h17_22 (chainextraL583k17h17_23))))))) (ChainAt.cons partextraL583k17h17_92 (ChainAt.cons partextraL583k17h17_93 (ChainAt.cons partextraL583k17h17_94 (ChainAt.cons partextraL583k17h17_95 (ChainAt.cons partextraL583k17h17_96 (ChainAt.cons partextraL583k17h17_97 (ChainAt.cons partextraL583k17h17_98 (ChainAt.cons partextraL583k17h17_99 (ChainAt.cons partextraL583k17h17_100 (ChainAt.cons partextraL583k17h17_101 (chainextraL583k17h17_102)))))))))))

private theorem chainextraL583k17h17_13 : ChainAt false policyextraL583k17h17 17 17 95437 0 1000000 :=
  ChainAt.cons partextraL583k17h17_13 (ChainAt.cons partextraL583k17h17_14 (ChainAt.cons partextraL583k17h17_15 (chainextraL583k17h17_16)))

private theorem coverextraL583k17h17 : Covers false policyextraL583k17h17 17 17 :=
  ChainAt.cons partextraL583k17h17_0 (ChainAt.cons partextraL583k17h17_1 (ChainAt.cons partextraL583k17h17_2 (ChainAt.cons partextraL583k17h17_3 (ChainAt.cons partextraL583k17h17_4 (ChainAt.cons partextraL583k17h17_5 (ChainAt.cons partextraL583k17h17_6 (ChainAt.cons partextraL583k17h17_7 (ChainAt.cons partextraL583k17h17_8 (ChainAt.cons partextraL583k17h17_9 (ChainAt.cons partextraL583k17h17_10 (ChainAt.cons partextraL583k17h17_11 (ChainAt.cons partextraL583k17h17_12 (chainextraL583k17h17_13)))))))))))))

theorem rangeextraL583k17h17 : Section 583 589 17 17 :=
  section_of (k:=17) (H:=17) (N:=583) (M:=589) (p:=10041) (u:=102302) (P:=39859) coverextraL583k17h17 tollextraL583k17h17 gainextraL583k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
