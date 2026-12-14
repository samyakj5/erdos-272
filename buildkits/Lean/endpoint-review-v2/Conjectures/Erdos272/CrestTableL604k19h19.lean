module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k19h19 : Mid.Policy := ⟨604, 631, 8, 5, 10774, 103381, false⟩

private theorem gainL604k19h19 : WorstPoint.Gram.checkGain true 18 45321 604 28 = true := by
  decide +kernel

private theorem tollL604k19h19 : WorstPoint.crestToll policyL604k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k19h19_0 : entry false policyL604k19h19 19 19 254000 171775 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_1 : entry false policyL604k19h19 19 19 171775 159011 4 1661341 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_2 : entry false policyL604k19h19 19 19 159011 152806 5 1598559 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_3 : entry false policyL604k19h19 19 19 152806 149564 5 1567129 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_4 : entry false policyL604k19h19 19 19 149564 147635 5 1550453 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_5 : entry false policyL604k19h19 19 19 147635 146461 5 1540445 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_6 : entry false policyL604k19h19 19 19 146461 145895 5 1534321 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_7 : entry false policyL604k19h19 19 19 145895 145523 5 1531361 0 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_9 : entry false policyL604k19h19 19 19 145523 135393 5 1529411 0 176771 = true := by
  decide +kernel

private theorem partL604k19h19_10 : entry false policyL604k19h19 19 19 135393 131226 5 1475343 0 176771 = true := by
  decide +kernel

private theorem partL604k19h19_11 : entry false policyL604k19h19 19 19 131226 129470 5 1452517 0 176771 = true := by
  decide +kernel

private theorem partL604k19h19_12 : entry false policyL604k19h19 19 19 129470 128660 5 1442789 0 176771 = true := by
  decide +kernel

private theorem partL604k19h19_13 : entry false policyL604k19h19 19 19 128660 128292 5 1438281 0 176771 = true := by
  decide +kernel

private theorem partL604k19h19_15 : entry false policyL604k19h19 19 19 128292 121116 5 1436227 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_16 : entry false policyL604k19h19 19 19 121116 114774 5 1395581 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_17 : entry false policyL604k19h19 19 19 114774 110345 5 1358645 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_18 : entry false policyL604k19h19 19 19 110345 107612 5 1332241 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_19 : entry false policyL604k19h19 19 19 107612 106056 5 1315683 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_20 : entry false policyL604k19h19 19 19 106056 105238 5 1306161 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_21 : entry false policyL604k19h19 19 19 105238 104821 5 1301129 0 88385 = true := by
  decide +kernel

private theorem partL604k19h19_23 : entry false policyL604k19h19 19 19 104821 98623 5 588969887522 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_24 : entry false policyL604k19h19 19 19 98623 90737 5 612973872654 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_25 : entry false policyL604k19h19 19 19 90737 80603 4 686995895408 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_26 : entry false policyL604k19h19 19 19 80603 67634 4 728381867518 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_27 : entry false policyL604k19h19 19 19 67634 51141 4 782669826440 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_28 : entry false policyL604k19h19 19 19 51141 29988 4 854055762140 0 44192 = true := by
  decide +kernel

private theorem partL604k19h19_29 : entry false policyL604k19h19 19 19 29988 0 4 696192 0 44192 = true := by
  decide +kernel

private theorem chainL604k19h19_27 : ChainAt false policyL604k19h19 19 19 67634 0 44192 :=
  ChainAt.cons partL604k19h19_27 (ChainAt.cons partL604k19h19_28 (ChainAt.endAt partL604k19h19_29))

private theorem partL604k19h19_30 : entry false policyL604k19h19 19 19 104821 102740 5 425407671170 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_31 : entry false policyL604k19h19 19 19 102740 100159 5 433261664504 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_32 : entry false policyL604k19h19 19 19 100159 96914 5 443045656018 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_33 : entry false policyL604k19h19 19 19 96914 92877 5 455409644982 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_34 : entry false policyL604k19h19 19 19 92877 87975 5 470893630638 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_35 : entry false policyL604k19h19 19 19 87975 81820 5 489853612220 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_36 : entry false policyL604k19h19 19 19 81820 74296 5 513907587328 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_37 : entry false policyL604k19h19 19 19 74296 64874 5 543705553756 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_38 : entry false policyL604k19h19 19 19 64874 53217 5 581657505572 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_39 : entry false policyL604k19h19 19 19 53217 37312 5 803054 44192 88385 = true := by
  decide +kernel

private theorem partL604k19h19_40 : entry false policyL604k19h19 19 19 37312 11265 5 593162 44192 88385 = true := by
  decide +kernel

private theorem chainL604k19h19_41 : ChainAt false policyL604k19h19 19 19 11265 44192 88385 :=
  ChainAt.close (by decide +kernel : min 88385 (Maple.exteriorCost 11265) < 44192)

private theorem chainL604k19h19_34 : ChainAt false policyL604k19h19 19 19 92877 44192 88385 :=
  ChainAt.cons partL604k19h19_34 (ChainAt.cons partL604k19h19_35 (ChainAt.cons partL604k19h19_36 (ChainAt.cons partL604k19h19_37 (ChainAt.cons partL604k19h19_38 (ChainAt.cons partL604k19h19_39 (ChainAt.cons partL604k19h19_40 (chainL604k19h19_41)))))))

private theorem chainL604k19h19_22 : ChainAt false policyL604k19h19 19 19 104821 0 88385 :=
  ChainAt.split (mid:=44192) (ChainAt.cons partL604k19h19_23 (ChainAt.cons partL604k19h19_24 (ChainAt.cons partL604k19h19_25 (ChainAt.cons partL604k19h19_26 (chainL604k19h19_27))))) (ChainAt.cons partL604k19h19_30 (ChainAt.cons partL604k19h19_31 (ChainAt.cons partL604k19h19_32 (ChainAt.cons partL604k19h19_33 (chainL604k19h19_34)))))

private theorem partL604k19h19_42 : entry false policyL604k19h19 19 19 128292 120044 5 1353671 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_43 : entry false policyL604k19h19 19 19 120044 115472 5 1296021 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_44 : entry false policyL604k19h19 19 19 115472 112765 5 1262741 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_45 : entry false policyL604k19h19 19 19 112765 111112 5 1242547 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_46 : entry false policyL604k19h19 19 19 111112 109906 5 1230025 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_47 : entry false policyL604k19h19 19 19 109906 109142 5 1220793 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_48 : entry false policyL604k19h19 19 19 109142 108729 5 1214903 88385 176771 = true := by
  decide +kernel

private theorem partL604k19h19_50 : entry false policyL604k19h19 19 19 108729 105893 5 1211705 88385 132578 = true := by
  decide +kernel

private theorem partL604k19h19_51 : entry false policyL604k19h19 19 19 105893 104140 5 1189467 88385 132578 = true := by
  decide +kernel

private theorem partL604k19h19_52 : entry false policyL604k19h19 19 19 104140 103088 5 1175475 88385 132578 = true := by
  decide +kernel

private theorem partL604k19h19_53 : entry false policyL604k19h19 19 19 103088 102499 5 1166981 88385 132578 = true := by
  decide +kernel

private theorem partL604k19h19_54 : entry false policyL604k19h19 19 19 102499 102154 5 1162195 88385 132578 = true := by
  decide +kernel

private theorem partL604k19h19_56 : entry false policyL604k19h19 19 19 102154 99219 5 274677434054 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_57 : entry false policyL604k19h19 19 19 99219 95479 5 285593420688 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_58 : entry false policyL604k19h19 19 19 95479 90733 5 299585402812 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_59 : entry false policyL604k19h19 19 19 90733 84696 5 317475378604 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_60 : entry false policyL604k19h19 19 19 84696 76987 5 340451344930 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_61 : entry false policyL604k19h19 19 19 76987 67094 5 370161296068 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_62 : entry false policyL604k19h19 19 19 67094 54101 5 408931219824 88385 110481 = true := by
  decide +kernel

private theorem partL604k19h19_63 : entry false policyL604k19h19 19 19 54101 35901 5 615922 88385 110481 = true := by
  decide +kernel

private theorem chainL604k19h19_64 : ChainAt false policyL604k19h19 19 19 35901 88385 110481 :=
  ChainAt.close (by decide +kernel : min 110481 (Maple.exteriorCost 35901) < 88385)

private theorem partL604k19h19_65 : entry false policyL604k19h19 19 19 102154 100272 5 1118589 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_66 : entry false policyL604k19h19 19 19 100272 98444 5 202273303858 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_67 : entry false policyL604k19h19 19 19 98444 96100 5 209023293774 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_68 : entry false policyL604k19h19 19 19 96100 93142 5 217711280382 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_69 : entry false policyL604k19h19 19 19 93142 89383 5 228723262670 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_70 : entry false policyL604k19h19 19 19 89383 84502 5 242799238700 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_71 : entry false policyL604k19h19 19 19 84502 78173 5 261217204722 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_72 : entry false policyL604k19h19 19 19 78173 69851 5 285343154598 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_73 : entry false policyL604k19h19 19 19 69851 58525 5 317495073562 110481 132578 = true := by
  decide +kernel

private theorem partL604k19h19_74 : entry false policyL604k19h19 19 19 58525 39661 5 362078904948 110481 132578 = true := by
  decide +kernel

private theorem chainL604k19h19_75 : ChainAt false policyL604k19h19 19 19 39661 110481 132578 :=
  ChainAt.close (by decide +kernel : min 132578 (Maple.exteriorCost 39661) < 110481)

private theorem chainL604k19h19_55 : ChainAt false policyL604k19h19 19 19 102154 88385 132578 :=
  ChainAt.split (mid:=110481) (ChainAt.cons partL604k19h19_56 (ChainAt.cons partL604k19h19_57 (ChainAt.cons partL604k19h19_58 (ChainAt.cons partL604k19h19_59 (ChainAt.cons partL604k19h19_60 (ChainAt.cons partL604k19h19_61 (ChainAt.cons partL604k19h19_62 (ChainAt.cons partL604k19h19_63 (chainL604k19h19_64))))))))) (ChainAt.cons partL604k19h19_65 (ChainAt.cons partL604k19h19_66 (ChainAt.cons partL604k19h19_67 (ChainAt.cons partL604k19h19_68 (ChainAt.cons partL604k19h19_69 (ChainAt.cons partL604k19h19_70 (ChainAt.cons partL604k19h19_71 (ChainAt.cons partL604k19h19_72 (ChainAt.cons partL604k19h19_73 (ChainAt.cons partL604k19h19_74 (chainL604k19h19_75)))))))))))

private theorem chainL604k19h19_54 : ChainAt false policyL604k19h19 19 19 102499 88385 132578 :=
  ChainAt.cons partL604k19h19_54 (chainL604k19h19_55)

private theorem partL604k19h19_76 : entry false policyL604k19h19 19 19 108729 106065 5 1134317 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_77 : entry false policyL604k19h19 19 19 106065 104244 5 1109337 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_78 : entry false policyL604k19h19 19 19 104244 103044 5 1091825 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_79 : entry false policyL604k19h19 19 19 103044 102332 5 1080079 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_80 : entry false policyL604k19h19 19 19 102332 101890 5 1073029 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_81 : entry false policyL604k19h19 19 19 101890 101585 5 1068621 132578 176771 = true := by
  decide +kernel

private theorem partL604k19h19_83 : entry false policyL604k19h19 19 19 101585 99693 5 1065565 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_84 : entry false policyL604k19h19 19 19 99693 98344 5 1046339 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_85 : entry false policyL604k19h19 19 19 98344 97253 5 130611162944 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_86 : entry false policyL604k19h19 19 19 97253 95849 5 134615155432 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_87 : entry false policyL604k19h19 19 19 95849 94032 5 139777145510 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_88 : entry false policyL604k19h19 19 19 94032 91705 5 146475132216 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_89 : entry false policyL604k19h19 19 19 91705 88620 5 155085114376 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_90 : entry false policyL604k19h19 19 19 88620 84599 5 166551089132 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_91 : entry false policyL604k19h19 19 19 84599 79172 5 181589052972 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_92 : entry false policyL604k19h19 19 19 79172 71632 5 202056996494 132578 154674 = true := by
  decide +kernel

private theorem partL604k19h19_93 : entry false policyL604k19h19 19 19 71632 60715 5 230824894200 132578 154674 = true := by
  decide +kernel

private theorem chainL604k19h19_94 : ChainAt false policyL604k19h19 19 19 60715 132578 154674 :=
  ChainAt.close (by decide +kernel : min 154674 (Maple.exteriorCost 60715) < 132578)

private theorem partL604k19h19_95 : entry false policyL604k19h19 19 19 101585 99081 5 1008319 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_96 : entry false policyL604k19h19 19 19 99081 97098 5 978893 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_97 : entry false policyL604k19h19 19 19 97098 95651 5 954633 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_98 : entry false policyL604k19h19 19 19 95651 94493 5 62314998648 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_99 : entry false policyL604k19h19 19 19 94493 92963 5 66544987838 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_100 : entry false policyL604k19h19 19 19 92963 90899 5 72146972978 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_101 : entry false policyL604k19h19 19 19 90899 87948 5 79726951770 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_102 : entry false policyL604k19h19 19 19 87948 83868 5 90610918708 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_103 : entry false policyL604k19h19 19 19 83868 77821 5 105750866038 154674 176771 = true := by
  decide +kernel

private theorem partL604k19h19_104 : entry false policyL604k19h19 19 19 77821 66863 5 128386762866 154674 176771 = true := by
  decide +kernel

private theorem chainL604k19h19_105 : ChainAt false policyL604k19h19 19 19 66863 154674 176771 :=
  ChainAt.close (by decide +kernel : min 176771 (Maple.exteriorCost 66863) < 154674)

private theorem chainL604k19h19_82 : ChainAt false policyL604k19h19 19 19 101585 132578 176771 :=
  ChainAt.split (mid:=154674) (ChainAt.cons partL604k19h19_83 (ChainAt.cons partL604k19h19_84 (ChainAt.cons partL604k19h19_85 (ChainAt.cons partL604k19h19_86 (ChainAt.cons partL604k19h19_87 (ChainAt.cons partL604k19h19_88 (ChainAt.cons partL604k19h19_89 (ChainAt.cons partL604k19h19_90 (ChainAt.cons partL604k19h19_91 (ChainAt.cons partL604k19h19_92 (ChainAt.cons partL604k19h19_93 (chainL604k19h19_94)))))))))))) (ChainAt.cons partL604k19h19_95 (ChainAt.cons partL604k19h19_96 (ChainAt.cons partL604k19h19_97 (ChainAt.cons partL604k19h19_98 (ChainAt.cons partL604k19h19_99 (ChainAt.cons partL604k19h19_100 (ChainAt.cons partL604k19h19_101 (ChainAt.cons partL604k19h19_102 (ChainAt.cons partL604k19h19_103 (ChainAt.cons partL604k19h19_104 (chainL604k19h19_105)))))))))))

private theorem chainL604k19h19_80 : ChainAt false policyL604k19h19 19 19 102332 132578 176771 :=
  ChainAt.cons partL604k19h19_80 (ChainAt.cons partL604k19h19_81 (chainL604k19h19_82))

private theorem chainL604k19h19_49 : ChainAt false policyL604k19h19 19 19 108729 88385 176771 :=
  ChainAt.split (mid:=132578) (ChainAt.cons partL604k19h19_50 (ChainAt.cons partL604k19h19_51 (ChainAt.cons partL604k19h19_52 (ChainAt.cons partL604k19h19_53 (chainL604k19h19_54))))) (ChainAt.cons partL604k19h19_76 (ChainAt.cons partL604k19h19_77 (ChainAt.cons partL604k19h19_78 (ChainAt.cons partL604k19h19_79 (chainL604k19h19_80)))))

private theorem chainL604k19h19_14 : ChainAt false policyL604k19h19 19 19 128292 0 176771 :=
  ChainAt.split (mid:=88385) (ChainAt.cons partL604k19h19_15 (ChainAt.cons partL604k19h19_16 (ChainAt.cons partL604k19h19_17 (ChainAt.cons partL604k19h19_18 (ChainAt.cons partL604k19h19_19 (ChainAt.cons partL604k19h19_20 (ChainAt.cons partL604k19h19_21 (chainL604k19h19_22)))))))) (ChainAt.cons partL604k19h19_42 (ChainAt.cons partL604k19h19_43 (ChainAt.cons partL604k19h19_44 (ChainAt.cons partL604k19h19_45 (ChainAt.cons partL604k19h19_46 (ChainAt.cons partL604k19h19_47 (ChainAt.cons partL604k19h19_48 (chainL604k19h19_49))))))))

private theorem chainL604k19h19_13 : ChainAt false policyL604k19h19 19 19 128660 0 176771 :=
  ChainAt.cons partL604k19h19_13 (chainL604k19h19_14)

private theorem partL604k19h19_106 : entry false policyL604k19h19 19 19 145523 136132 5 1376461 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_107 : entry false policyL604k19h19 19 19 136132 129015 5 1299887 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_108 : entry false policyL604k19h19 19 19 129015 123448 5 1237431 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_109 : entry false policyL604k19h19 19 19 123448 119132 5 1185301 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_110 : entry false policyL604k19h19 19 19 119132 115356 5 1142507 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_111 : entry false policyL604k19h19 19 19 115356 112100 5 1103057 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_112 : entry false policyL604k19h19 19 19 112100 109420 5 1067283 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_113 : entry false policyL604k19h19 19 19 109420 106963 5 1036425 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_114 : entry false policyL604k19h19 19 19 106963 104606 5 1006847 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_115 : entry false policyL604k19h19 19 19 104606 102415 5 977151 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_116 : entry false policyL604k19h19 19 19 102415 100384 5 948209 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_117 : entry false policyL604k19h19 19 19 100384 98092 5 920053 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_118 : entry false policyL604k19h19 19 19 98092 95799 5 886483 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_119 : entry false policyL604k19h19 19 19 95799 93408 5 850621 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_120 : entry false policyL604k19h19 19 19 93408 90806 5 810211 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_121 : entry false policyL604k19h19 19 19 90806 87510 5 2380764056 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_122 : entry false policyL604k19h19 19 19 87510 80579 5 14438704634 176771 1000000 = true := by
  decide +kernel

private theorem partL604k19h19_123 : entry false policyL604k19h19 19 19 80579 61332 5 40012406442 176771 1000000 = true := by
  decide +kernel

private theorem chainL604k19h19_124 : ChainAt false policyL604k19h19 19 19 61332 176771 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 61332) < 176771)

private theorem chainL604k19h19_110 : ChainAt false policyL604k19h19 19 19 119132 176771 1000000 :=
  ChainAt.cons partL604k19h19_110 (ChainAt.cons partL604k19h19_111 (ChainAt.cons partL604k19h19_112 (ChainAt.cons partL604k19h19_113 (ChainAt.cons partL604k19h19_114 (ChainAt.cons partL604k19h19_115 (ChainAt.cons partL604k19h19_116 (ChainAt.cons partL604k19h19_117 (ChainAt.cons partL604k19h19_118 (ChainAt.cons partL604k19h19_119 (ChainAt.cons partL604k19h19_120 (ChainAt.cons partL604k19h19_121 (ChainAt.cons partL604k19h19_122 (ChainAt.cons partL604k19h19_123 (chainL604k19h19_124))))))))))))))

private theorem chainL604k19h19_8 : ChainAt false policyL604k19h19 19 19 145523 0 1000000 :=
  ChainAt.split (mid:=176771) (ChainAt.cons partL604k19h19_9 (ChainAt.cons partL604k19h19_10 (ChainAt.cons partL604k19h19_11 (ChainAt.cons partL604k19h19_12 (chainL604k19h19_13))))) (ChainAt.cons partL604k19h19_106 (ChainAt.cons partL604k19h19_107 (ChainAt.cons partL604k19h19_108 (ChainAt.cons partL604k19h19_109 (chainL604k19h19_110)))))

private theorem coverL604k19h19 : Covers false policyL604k19h19 19 19 :=
  ChainAt.cons partL604k19h19_0 (ChainAt.cons partL604k19h19_1 (ChainAt.cons partL604k19h19_2 (ChainAt.cons partL604k19h19_3 (ChainAt.cons partL604k19h19_4 (ChainAt.cons partL604k19h19_5 (ChainAt.cons partL604k19h19_6 (ChainAt.cons partL604k19h19_7 (chainL604k19h19_8))))))))

theorem rangeL604k19h19 : Section 604 631 19 19 :=
  section_of (p:=10774) (u:=103381) (P:=45321) coverL604k19h19 tollL604k19h19 gainL604k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
