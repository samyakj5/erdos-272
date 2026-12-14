module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 583 to 586, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL583k17h17 : Mid.Policy := ⟨583, 586, 8, 5, 9962, 102547, false⟩

private theorem gainL583k17h17 : WorstPoint.Gram.checkGain true 16 40238 583 4 = true := by
  decide +kernel

private theorem tollL583k17h17 : WorstPoint.crestToll policyL583k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL583k17h17_0 : entry false policyL583k17h17 17 17 254000 159289 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_1 : entry false policyL583k17h17 17 17 159289 140462 4 1599953 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_2 : entry false policyL583k17h17 17 17 140462 130570 4 1502643 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_3 : entry false policyL583k17h17 17 17 130570 125118 4 1448891 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_4 : entry false policyL583k17h17 17 17 125118 122339 4 1418393 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_5 : entry false policyL583k17h17 17 17 122339 115306 4 1402591 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_6 : entry false policyL583k17h17 17 17 115306 109616 4 1361781 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_7 : entry false policyL583k17h17 17 17 109616 105461 4 1327845 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_8 : entry false policyL583k17h17 17 17 105461 102822 4 1302503 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_9 : entry false policyL583k17h17 17 17 102822 101003 4 1286147 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_10 : entry false policyL583k17h17 17 17 101003 99836 4 1274751 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_11 : entry false policyL583k17h17 17 17 99836 98991 4 1267385 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_12 : entry false policyL583k17h17 17 17 98991 98448 4 1262025 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_13 : entry false policyL583k17h17 17 17 98448 98116 4 1258569 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_14 : entry false policyL583k17h17 17 17 98116 97892 4 1256451 0 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_16 : entry false policyL583k17h17 17 17 97892 91877 4 1255019 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_17 : entry false policyL583k17h17 17 17 91877 88640 4 1215961 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_18 : entry false policyL583k17h17 17 17 88640 87136 4 1194411 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_19 : entry false policyL583k17h17 17 17 87136 86320 4 1184265 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_20 : entry false policyL583k17h17 17 17 86320 85628 4 1178723 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_21 : entry false policyL583k17h17 17 17 85628 85333 4 1174003 0 109990 = true := by
  decide +kernel

private theorem partL583k17h17_23 : entry false policyL583k17h17 17 17 85333 82173 4 1171985 0 54995 = true := by
  decide +kernel

private theorem partL583k17h17_24 : entry false policyL583k17h17 17 17 82173 80552 4 1150145 0 54995 = true := by
  decide +kernel

private theorem partL583k17h17_25 : entry false policyL583k17h17 17 17 80552 79797 4 1138779 0 54995 = true := by
  decide +kernel

private theorem partL583k17h17_26 : entry false policyL583k17h17 17 17 79797 79426 4 1133447 0 54995 = true := by
  decide +kernel

private theorem partL583k17h17_28 : entry false policyL583k17h17 17 17 79426 77561 4 1130817 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_29 : entry false policyL583k17h17 17 17 77561 76595 4 1117503 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_30 : entry false policyL583k17h17 17 17 76595 76066 4 1110545 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_31 : entry false policyL583k17h17 17 17 76066 75454 4 760783867496 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_32 : entry false policyL583k17h17 17 17 75454 74543 4 763353865618 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_33 : entry false policyL583k17h17 17 17 74543 73183 4 767187862800 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_34 : entry false policyL583k17h17 17 17 73183 71151 4 772923858528 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_35 : entry false policyL583k17h17 17 17 71151 68106 4 781527852002 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_36 : entry false policyL583k17h17 17 17 68106 63614 4 794493841888 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_37 : entry false policyL583k17h17 17 17 63614 56957 4 813787826170 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_38 : entry false policyL583k17h17 17 17 56957 46977 4 842755800892 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_39 : entry false policyL583k17h17 17 17 46977 31858 4 887069757546 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_40 : entry false policyL583k17h17 17 17 31858 7784 4 717464 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_41 : entry false policyL583k17h17 17 17 7784 0 2 356418 0 27497 = true := by
  decide +kernel

private theorem partL583k17h17_42 : entry false policyL583k17h17 17 17 79426 78151 4 1085085 27497 54995 = true := by
  decide +kernel

private theorem partL583k17h17_43 : entry false policyL583k17h17 17 17 78151 77470 4 1075101 27497 54995 = true := by
  decide +kernel

private theorem partL583k17h17_44 : entry false policyL583k17h17 17 17 77470 77136 4 1069727 27497 54995 = true := by
  decide +kernel

private theorem partL583k17h17_46 : entry false policyL583k17h17 17 17 77136 75886 4 651683718762 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_47 : entry false policyL583k17h17 17 17 75886 74016 4 656841713956 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_48 : entry false policyL583k17h17 17 17 74016 71228 4 664581706602 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_49 : entry false policyL583k17h17 17 17 71228 67064 4 676181695256 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_50 : entry false policyL583k17h17 17 17 67064 60825 4 693635677380 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_51 : entry false policyL583k17h17 17 17 60825 51416 4 720093648222 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_52 : entry false policyL583k17h17 17 17 51416 37097 4 760717597492 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_53 : entry false policyL583k17h17 17 17 37097 14517 4 824327496508 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_54 : entry false policyL583k17h17 17 17 14517 0 2 182280 27497 41246 = true := by
  decide +kernel

private theorem partL583k17h17_55 : entry false policyL583k17h17 17 17 77136 76208 4 1040473 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_56 : entry false policyL583k17h17 17 17 76208 75568 4 603681636342 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_57 : entry false policyL583k17h17 17 17 75568 74649 4 606303633540 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_58 : entry false policyL583k17h17 17 17 74649 73270 4 610077629472 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_59 : entry false policyL583k17h17 17 17 73270 71189 4 615753623252 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_60 : entry false policyL583k17h17 17 17 71189 68073 4 624349613602 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_61 : entry false policyL583k17h17 17 17 68073 63435 4 637293598512 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_62 : entry false policyL583k17h17 17 17 63435 56452 4 656723574468 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_63 : entry false policyL583k17h17 17 17 56452 45891 4 686355533980 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_64 : entry false policyL583k17h17 17 17 45891 29599 4 732087459254 41246 54995 = true := by
  decide +kernel

private theorem partL583k17h17_65 : entry false policyL583k17h17 17 17 29599 1829 4 473844 41246 54995 = true := by
  decide +kernel

private theorem chainL583k17h17_66 : ChainAt false policyL583k17h17 17 17 1829 41246 54995 :=
  ChainAt.close (by decide +kernel : min 54995 (Maple.exteriorCost 1829) < 41246)

private theorem chainL583k17h17_64 : ChainAt false policyL583k17h17 17 17 45891 41246 54995 :=
  ChainAt.cons partL583k17h17_64 (ChainAt.cons partL583k17h17_65 (chainL583k17h17_66))

private theorem chainL583k17h17_45 : ChainAt false policyL583k17h17 17 17 77136 27497 54995 :=
  ChainAt.split (mid:=41246) (ChainAt.cons partL583k17h17_46 (ChainAt.cons partL583k17h17_47 (ChainAt.cons partL583k17h17_48 (ChainAt.cons partL583k17h17_49 (ChainAt.cons partL583k17h17_50 (ChainAt.cons partL583k17h17_51 (ChainAt.cons partL583k17h17_52 (ChainAt.cons partL583k17h17_53 (ChainAt.endAt partL583k17h17_54))))))))) (ChainAt.cons partL583k17h17_55 (ChainAt.cons partL583k17h17_56 (ChainAt.cons partL583k17h17_57 (ChainAt.cons partL583k17h17_58 (ChainAt.cons partL583k17h17_59 (ChainAt.cons partL583k17h17_60 (ChainAt.cons partL583k17h17_61 (ChainAt.cons partL583k17h17_62 (ChainAt.cons partL583k17h17_63 (chainL583k17h17_64))))))))))

private theorem chainL583k17h17_27 : ChainAt false policyL583k17h17 17 17 79426 0 54995 :=
  ChainAt.split (mid:=27497) (ChainAt.cons partL583k17h17_28 (ChainAt.cons partL583k17h17_29 (ChainAt.cons partL583k17h17_30 (ChainAt.cons partL583k17h17_31 (ChainAt.cons partL583k17h17_32 (ChainAt.cons partL583k17h17_33 (ChainAt.cons partL583k17h17_34 (ChainAt.cons partL583k17h17_35 (ChainAt.cons partL583k17h17_36 (ChainAt.cons partL583k17h17_37 (ChainAt.cons partL583k17h17_38 (ChainAt.cons partL583k17h17_39 (ChainAt.cons partL583k17h17_40 (ChainAt.endAt partL583k17h17_41)))))))))))))) (ChainAt.cons partL583k17h17_42 (ChainAt.cons partL583k17h17_43 (ChainAt.cons partL583k17h17_44 (chainL583k17h17_45))))

private theorem partL583k17h17_67 : entry false policyL583k17h17 17 17 85333 83201 4 1081731 54995 109990 = true := by
  decide +kernel

private theorem partL583k17h17_68 : entry false policyL583k17h17 17 17 83201 82073 4 1063951 54995 109990 = true := by
  decide +kernel

private theorem partL583k17h17_69 : entry false policyL583k17h17 17 17 82073 81456 4 1054409 54995 109990 = true := by
  decide +kernel

private theorem partL583k17h17_70 : entry false policyL583k17h17 17 17 81456 81148 4 1049149 54995 109990 = true := by
  decide +kernel

private theorem partL583k17h17_72 : entry false policyL583k17h17 17 17 81148 79395 4 1046511 54995 82492 = true := by
  decide +kernel

private theorem partL583k17h17_73 : entry false policyL583k17h17 17 17 79395 78462 4 1031357 54995 82492 = true := by
  decide +kernel

private theorem partL583k17h17_74 : entry false policyL583k17h17 17 17 78462 77935 4 1023189 54995 82492 = true := by
  decide +kernel

private theorem partL583k17h17_75 : entry false policyL583k17h17 17 17 77935 77664 4 1018543 54995 82492 = true := by
  decide +kernel

private theorem partL583k17h17_77 : entry false policyL583k17h17 17 17 77664 76561 4 1016143 54995 68743 = true := by
  decide +kernel

private theorem partL583k17h17_78 : entry false policyL583k17h17 17 17 76561 75986 4 1006315 54995 68743 = true := by
  decide +kernel

private theorem partL583k17h17_79 : entry false policyL583k17h17 17 17 75986 75704 4 1001147 54995 68743 = true := by
  decide +kernel

private theorem partL583k17h17_81 : entry false policyL583k17h17 17 17 75704 74184 4 554231552830 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_82 : entry false policyL583k17h17 17 17 74184 71890 4 560427545180 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_83 : entry false policyL583k17h17 17 17 71890 68462 4 569815533244 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_84 : entry false policyL583k17h17 17 17 68462 63229 4 583929514454 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_85 : entry false policyL583k17h17 17 17 63229 55281 4 605673483242 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_86 : entry false policyL583k17h17 17 17 55281 43008 4 639181428428 54995 61869 = true := by
  decide +kernel

private theorem partL583k17h17_87 : entry false policyL583k17h17 17 17 43008 23527 4 692129315792 54995 61869 = true := by
  decide +kernel

private theorem chainL583k17h17_88 : ChainAt false policyL583k17h17 17 17 23527 54995 61869 :=
  ChainAt.close (by decide +kernel : min 61869 (Maple.exteriorCost 23527) < 54995)

private theorem chainL583k17h17_85 : ChainAt false policyL583k17h17 17 17 63229 54995 61869 :=
  ChainAt.cons partL583k17h17_85 (ChainAt.cons partL583k17h17_86 (ChainAt.cons partL583k17h17_87 (chainL583k17h17_88)))

private theorem partL583k17h17_89 : entry false policyL583k17h17 17 17 75704 74672 4 528597511194 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_90 : entry false policyL583k17h17 17 17 74672 73117 4 532785505676 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_91 : entry false policyL583k17h17 17 17 73117 70735 4 539113497162 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_92 : entry false policyL583k17h17 17 17 70735 67156 4 548847483634 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_93 : entry false policyL583k17h17 17 17 67156 61738 4 563565462082 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_94 : entry false policyL583k17h17 17 17 61738 53407 4 586059426166 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_95 : entry false policyL583k17h17 17 17 53407 40517 4 621173360688 61869 68743 = true := by
  decide +kernel

private theorem partL583k17h17_96 : entry false policyL583k17h17 17 17 40517 19523 4 676833214728 61869 68743 = true := by
  decide +kernel

private theorem chainL583k17h17_97 : ChainAt false policyL583k17h17 17 17 19523 61869 68743 :=
  ChainAt.close (by decide +kernel : min 68743 (Maple.exteriorCost 19523) < 61869)

private theorem chainL583k17h17_93 : ChainAt false policyL583k17h17 17 17 67156 61869 68743 :=
  ChainAt.cons partL583k17h17_93 (ChainAt.cons partL583k17h17_94 (ChainAt.cons partL583k17h17_95 (ChainAt.cons partL583k17h17_96 (chainL583k17h17_97))))

private theorem chainL583k17h17_80 : ChainAt false policyL583k17h17 17 17 75704 54995 68743 :=
  ChainAt.split (mid:=61869) (ChainAt.cons partL583k17h17_81 (ChainAt.cons partL583k17h17_82 (ChainAt.cons partL583k17h17_83 (ChainAt.cons partL583k17h17_84 (chainL583k17h17_85))))) (ChainAt.cons partL583k17h17_89 (ChainAt.cons partL583k17h17_90 (ChainAt.cons partL583k17h17_91 (ChainAt.cons partL583k17h17_92 (chainL583k17h17_93)))))

private theorem partL583k17h17_98 : entry false policyL583k17h17 17 17 77664 76542 4 984551 68743 82492 = true := by
  decide +kernel

private theorem partL583k17h17_99 : entry false policyL583k17h17 17 17 76542 75945 4 973843 68743 82492 = true := by
  decide +kernel

private theorem partL583k17h17_100 : entry false policyL583k17h17 17 17 75945 75610 4 968089 68743 82492 = true := by
  decide +kernel

private theorem partL583k17h17_102 : entry false policyL583k17h17 17 17 75610 74914 5 964841 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_103 : entry false policyL583k17h17 17 17 74914 73918 4 506237464290 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_104 : entry false policyL583k17h17 17 17 73918 72414 4 510271458514 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_105 : entry false policyL583k17h17 17 17 72414 70147 4 516379449576 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_106 : entry false policyL583k17h17 17 17 70147 66713 4 525621435584 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_107 : entry false policyL583k17h17 17 17 66713 61449 4 539705413072 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_108 : entry false policyL583k17h17 17 17 61449 53387 4 561493374904 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_109 : entry false policyL583k17h17 17 17 53387 40812 4 595349304808 68743 75617 = true := by
  decide +kernel

private theorem partL583k17h17_110 : entry false policyL583k17h17 17 17 40812 19973 4 649407139616 68743 75617 = true := by
  decide +kernel

private theorem chainL583k17h17_111 : ChainAt false policyL583k17h17 17 17 19973 68743 75617 :=
  ChainAt.close (by decide +kernel : min 75617 (Maple.exteriorCost 19973) < 68743)

private theorem chainL583k17h17_106 : ChainAt false policyL583k17h17 17 17 70147 68743 75617 :=
  ChainAt.cons partL583k17h17_106 (ChainAt.cons partL583k17h17_107 (ChainAt.cons partL583k17h17_108 (ChainAt.cons partL583k17h17_109 (ChainAt.cons partL583k17h17_110 (chainL583k17h17_111)))))

private theorem partL583k17h17_112 : entry false policyL583k17h17 17 17 75610 74655 5 947019 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_113 : entry false policyL583k17h17 17 17 74655 73889 5 937315 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_114 : entry false policyL583k17h17 17 17 73889 72790 4 484887414330 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_115 : entry false policyL583k17h17 17 17 72790 71112 4 489333407344 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_116 : entry false policyL583k17h17 17 17 71112 68557 4 496139396354 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_117 : entry false policyL583k17h17 17 17 68557 64704 4 506547378820 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_118 : entry false policyL583k17h17 17 17 64704 58796 4 522351350296 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_119 : entry false policyL583k17h17 17 17 58796 49635 4 546833300470 75617 82492 = true := by
  decide +kernel

private theorem partL583k17h17_120 : entry false policyL583k17h17 17 17 49635 34961 4 585429200712 75617 82492 = true := by
  decide +kernel

private theorem chainL583k17h17_121 : ChainAt false policyL583k17h17 17 17 34961 75617 82492 :=
  ChainAt.close (by decide +kernel : min 82492 (Maple.exteriorCost 34961) < 75617)

private theorem chainL583k17h17_116 : ChainAt false policyL583k17h17 17 17 71112 75617 82492 :=
  ChainAt.cons partL583k17h17_116 (ChainAt.cons partL583k17h17_117 (ChainAt.cons partL583k17h17_118 (ChainAt.cons partL583k17h17_119 (ChainAt.cons partL583k17h17_120 (chainL583k17h17_121)))))

private theorem chainL583k17h17_101 : ChainAt false policyL583k17h17 17 17 75610 68743 82492 :=
  ChainAt.split (mid:=75617) (ChainAt.cons partL583k17h17_102 (ChainAt.cons partL583k17h17_103 (ChainAt.cons partL583k17h17_104 (ChainAt.cons partL583k17h17_105 (chainL583k17h17_106))))) (ChainAt.cons partL583k17h17_112 (ChainAt.cons partL583k17h17_113 (ChainAt.cons partL583k17h17_114 (ChainAt.cons partL583k17h17_115 (chainL583k17h17_116)))))

private theorem chainL583k17h17_76 : ChainAt false policyL583k17h17 17 17 77664 54995 82492 :=
  ChainAt.split (mid:=68743) (ChainAt.cons partL583k17h17_77 (ChainAt.cons partL583k17h17_78 (ChainAt.cons partL583k17h17_79 (chainL583k17h17_80)))) (ChainAt.cons partL583k17h17_98 (ChainAt.cons partL583k17h17_99 (ChainAt.cons partL583k17h17_100 (chainL583k17h17_101))))

private theorem partL583k17h17_122 : entry false policyL583k17h17 17 17 81148 79435 4 984371 82492 109990 = true := by
  decide +kernel

private theorem partL583k17h17_123 : entry false policyL583k17h17 17 17 79435 78457 4 967397 82492 109990 = true := by
  decide +kernel

private theorem partL583k17h17_124 : entry false policyL583k17h17 17 17 78457 77870 4 957543 82492 109990 = true := by
  decide +kernel

private theorem partL583k17h17_125 : entry false policyL583k17h17 17 17 77870 77519 4 951569 82492 109990 = true := by
  decide +kernel

private theorem partL583k17h17_127 : entry false policyL583k17h17 17 17 77519 76369 4 947975 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_128 : entry false policyL583k17h17 17 17 76369 75713 4 936081 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_129 : entry false policyL583k17h17 17 17 75713 75238 5 929213 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_130 : entry false policyL583k17h17 17 17 75238 74857 5 924203 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_131 : entry false policyL583k17h17 17 17 74857 74557 5 920157 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_132 : entry false policyL583k17h17 17 17 74557 74311 5 916959 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_133 : entry false policyL583k17h17 17 17 74311 74075 5 914325 82492 96241 = true := by
  decide +kernel

private theorem partL583k17h17_135 : entry false policyL583k17h17 17 17 74075 73119 5 911789 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_136 : entry false policyL583k17h17 17 17 73119 71982 4 462565363990 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_137 : entry false policyL583k17h17 17 17 71982 70279 4 467155356062 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_138 : entry false policyL583k17h17 17 17 70279 67679 4 474049343790 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_139 : entry false policyL583k17h17 17 17 67679 63681 4 484621324046 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_140 : entry false policyL583k17h17 17 17 63681 57538 4 500991290918 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_141 : entry false policyL583k17h17 17 17 57538 47841 4 526415231464 82492 89366 = true := by
  decide +kernel

private theorem partL583k17h17_142 : entry false policyL583k17h17 17 17 47841 31879 4 567247100076 82492 89366 = true := by
  decide +kernel

private theorem chainL583k17h17_143 : ChainAt false policyL583k17h17 17 17 31879 82492 89366 :=
  ChainAt.close (by decide +kernel : min 89366 (Maple.exteriorCost 31879) < 82492)

private theorem chainL583k17h17_135 : ChainAt false policyL583k17h17 17 17 74075 82492 89366 :=
  ChainAt.cons partL583k17h17_135 (ChainAt.cons partL583k17h17_136 (ChainAt.cons partL583k17h17_137 (ChainAt.cons partL583k17h17_138 (ChainAt.cons partL583k17h17_139 (ChainAt.cons partL583k17h17_140 (ChainAt.cons partL583k17h17_141 (ChainAt.cons partL583k17h17_142 (chainL583k17h17_143))))))))

private theorem partL583k17h17_144 : entry false policyL583k17h17 17 17 74075 72780 5 890917 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_145 : entry false policyL583k17h17 17 17 72780 71644 5 876143 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_146 : entry false policyL583k17h17 17 17 71644 70055 4 443145306064 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_147 : entry false policyL583k17h17 17 17 70055 67647 4 449559293538 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_148 : entry false policyL583k17h17 17 17 67647 63931 4 459317273516 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_149 : entry false policyL583k17h17 17 17 63931 58176 4 474473239736 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_150 : entry false policyL583k17h17 17 17 58176 49038 4 498181178252 89366 96241 = true := by
  decide +kernel

private theorem partL583k17h17_151 : entry false policyL583k17h17 17 17 49038 33720 4 536433037462 89366 96241 = true := by
  decide +kernel

private theorem chainL583k17h17_152 : ChainAt false policyL583k17h17 17 17 33720 89366 96241 :=
  ChainAt.close (by decide +kernel : min 96241 (Maple.exteriorCost 33720) < 89366)

private theorem chainL583k17h17_144 : ChainAt false policyL583k17h17 17 17 74075 89366 96241 :=
  ChainAt.cons partL583k17h17_144 (ChainAt.cons partL583k17h17_145 (ChainAt.cons partL583k17h17_146 (ChainAt.cons partL583k17h17_147 (ChainAt.cons partL583k17h17_148 (ChainAt.cons partL583k17h17_149 (ChainAt.cons partL583k17h17_150 (ChainAt.cons partL583k17h17_151 (chainL583k17h17_152))))))))

private theorem chainL583k17h17_134 : ChainAt false policyL583k17h17 17 17 74075 82492 96241 :=
  ChainAt.split (mid:=89366) (chainL583k17h17_135) (chainL583k17h17_144)

private theorem partL583k17h17_153 : entry false policyL583k17h17 17 17 77519 76005 5 908331 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_154 : entry false policyL583k17h17 17 17 76005 74747 5 891121 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_155 : entry false policyL583k17h17 17 17 74747 73629 5 876489 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_156 : entry false policyL583k17h17 17 17 73629 72665 5 863217 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_157 : entry false policyL583k17h17 17 17 72665 71815 5 851555 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_158 : entry false policyL583k17h17 17 17 71815 71137 5 841099 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_159 : entry false policyL583k17h17 17 17 71137 70483 5 832637 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_160 : entry false policyL583k17h17 17 17 70483 69847 5 824365 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_161 : entry false policyL583k17h17 17 17 69847 69259 5 816215 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_162 : entry false policyL583k17h17 17 17 69259 68460 4 427443236024 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_163 : entry false policyL583k17h17 17 17 68460 67221 4 430669228726 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_164 : entry false policyL583k17h17 17 17 67221 65323 4 435683217044 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_165 : entry false policyL583k17h17 17 17 65323 62378 4 443389198210 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_166 : entry false policyL583k17h17 17 17 62378 57730 4 455405166342 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_167 : entry false policyL583k17h17 17 17 57730 50355 4 474523107324 96241 109990 = true := by
  decide +kernel

private theorem partL583k17h17_168 : entry false policyL583k17h17 17 17 50355 36485 4 505248971058 96241 109990 = true := by
  decide +kernel

private theorem chainL583k17h17_169 : ChainAt false policyL583k17h17 17 17 36485 96241 109990 :=
  ChainAt.close (by decide +kernel : min 109990 (Maple.exteriorCost 36485) < 96241)

private theorem chainL583k17h17_161 : ChainAt false policyL583k17h17 17 17 69847 96241 109990 :=
  ChainAt.cons partL583k17h17_161 (ChainAt.cons partL583k17h17_162 (ChainAt.cons partL583k17h17_163 (ChainAt.cons partL583k17h17_164 (ChainAt.cons partL583k17h17_165 (ChainAt.cons partL583k17h17_166 (ChainAt.cons partL583k17h17_167 (ChainAt.cons partL583k17h17_168 (chainL583k17h17_169))))))))

private theorem chainL583k17h17_126 : ChainAt false policyL583k17h17 17 17 77519 82492 109990 :=
  ChainAt.split (mid:=96241) (ChainAt.cons partL583k17h17_127 (ChainAt.cons partL583k17h17_128 (ChainAt.cons partL583k17h17_129 (ChainAt.cons partL583k17h17_130 (ChainAt.cons partL583k17h17_131 (ChainAt.cons partL583k17h17_132 (ChainAt.cons partL583k17h17_133 (chainL583k17h17_134)))))))) (ChainAt.cons partL583k17h17_153 (ChainAt.cons partL583k17h17_154 (ChainAt.cons partL583k17h17_155 (ChainAt.cons partL583k17h17_156 (ChainAt.cons partL583k17h17_157 (ChainAt.cons partL583k17h17_158 (ChainAt.cons partL583k17h17_159 (ChainAt.cons partL583k17h17_160 (chainL583k17h17_161)))))))))

private theorem chainL583k17h17_71 : ChainAt false policyL583k17h17 17 17 81148 54995 109990 :=
  ChainAt.split (mid:=82492) (ChainAt.cons partL583k17h17_72 (ChainAt.cons partL583k17h17_73 (ChainAt.cons partL583k17h17_74 (ChainAt.cons partL583k17h17_75 (chainL583k17h17_76))))) (ChainAt.cons partL583k17h17_122 (ChainAt.cons partL583k17h17_123 (ChainAt.cons partL583k17h17_124 (ChainAt.cons partL583k17h17_125 (chainL583k17h17_126)))))

private theorem chainL583k17h17_22 : ChainAt false policyL583k17h17 17 17 85333 0 109990 :=
  ChainAt.split (mid:=54995) (ChainAt.cons partL583k17h17_23 (ChainAt.cons partL583k17h17_24 (ChainAt.cons partL583k17h17_25 (ChainAt.cons partL583k17h17_26 (chainL583k17h17_27))))) (ChainAt.cons partL583k17h17_67 (ChainAt.cons partL583k17h17_68 (ChainAt.cons partL583k17h17_69 (ChainAt.cons partL583k17h17_70 (chainL583k17h17_71)))))

private theorem partL583k17h17_170 : entry false policyL583k17h17 17 17 97892 93764 4 1080663 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_171 : entry false policyL583k17h17 17 17 93764 90641 4 1041229 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_172 : entry false policyL583k17h17 17 17 90641 88372 4 1010085 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_173 : entry false policyL583k17h17 17 17 88372 86744 4 986659 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_174 : entry false policyL583k17h17 17 17 86744 85597 4 969397 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_175 : entry false policyL583k17h17 17 17 85597 84527 4 956993 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_176 : entry false policyL583k17h17 17 17 84527 83680 4 945229 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_177 : entry false policyL583k17h17 17 17 83680 83084 4 935777 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_178 : entry false policyL583k17h17 17 17 83084 82638 4 929053 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_179 : entry false policyL583k17h17 17 17 82638 82321 4 923977 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_180 : entry false policyL583k17h17 17 17 82321 82094 4 920347 109990 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_182 : entry false policyL583k17h17 17 17 82094 79991 4 917737 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_183 : entry false policyL583k17h17 17 17 79991 78706 4 893065 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_184 : entry false policyL583k17h17 17 17 78706 77887 4 877531 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_185 : entry false policyL583k17h17 17 17 77887 77259 5 867435 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_186 : entry false policyL583k17h17 17 17 77259 76509 5 859585 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_187 : entry false policyL583k17h17 17 17 76509 75883 5 850083 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_188 : entry false policyL583k17h17 17 17 75883 75319 5 842039 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_189 : entry false policyL583k17h17 17 17 75319 74828 5 834699 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_190 : entry false policyL583k17h17 17 17 74828 74305 5 828239 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_191 : entry false policyL583k17h17 17 17 74305 73784 5 821281 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_192 : entry false policyL583k17h17 17 17 73784 73316 5 814267 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_193 : entry false policyL583k17h17 17 17 73316 72859 5 807895 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_194 : entry false policyL583k17h17 17 17 72859 72484 5 801605 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_195 : entry false policyL583k17h17 17 17 72484 72138 5 796393 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_196 : entry false policyL583k17h17 17 17 72138 71817 5 791541 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_197 : entry false policyL583k17h17 17 17 71817 71522 5 787001 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_198 : entry false policyL583k17h17 17 17 71522 71241 5 782797 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_199 : entry false policyL583k17h17 17 17 71241 70959 5 778765 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_200 : entry false policyL583k17h17 17 17 70959 70682 5 774687 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_201 : entry false policyL583k17h17 17 17 70682 70109 5 770651 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_202 : entry false policyL583k17h17 17 17 70109 69601 5 762209 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_203 : entry false policyL583k17h17 17 17 69601 69086 5 754611 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_204 : entry false policyL583k17h17 17 17 69086 68487 5 746797 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_205 : entry false policyL583k17h17 17 17 68487 67885 5 737557 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_206 : entry false policyL583k17h17 17 17 67885 67263 5 728101 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_207 : entry false policyL583k17h17 17 17 67263 66636 5 718143 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_208 : entry false policyL583k17h17 17 17 66636 65868 5 707895 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_209 : entry false policyL583k17h17 17 17 65868 64909 5 695041 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_210 : entry false policyL583k17h17 17 17 64909 63721 5 678481 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_211 : entry false policyL583k17h17 17 17 63721 62174 5 657089 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_212 : entry false policyL583k17h17 17 17 62174 59493 4 627540 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_213 : entry false policyL583k17h17 17 17 59493 53653 4 416528986948 109990 145232 = true := by
  decide +kernel

private theorem partL583k17h17_214 : entry false policyL583k17h17 17 17 53653 38786 4 440552828114 109990 145232 = true := by
  decide +kernel

private theorem chainL583k17h17_215 : ChainAt false policyL583k17h17 17 17 38786 109990 145232 :=
  ChainAt.close (by decide +kernel : min 145232 (Maple.exteriorCost 38786) < 109990)

private theorem chainL583k17h17_209 : ChainAt false policyL583k17h17 17 17 65868 109990 145232 :=
  ChainAt.cons partL583k17h17_209 (ChainAt.cons partL583k17h17_210 (ChainAt.cons partL583k17h17_211 (ChainAt.cons partL583k17h17_212 (ChainAt.cons partL583k17h17_213 (ChainAt.cons partL583k17h17_214 (chainL583k17h17_215))))))

private theorem chainL583k17h17_195 : ChainAt false policyL583k17h17 17 17 72484 109990 145232 :=
  ChainAt.cons partL583k17h17_195 (ChainAt.cons partL583k17h17_196 (ChainAt.cons partL583k17h17_197 (ChainAt.cons partL583k17h17_198 (ChainAt.cons partL583k17h17_199 (ChainAt.cons partL583k17h17_200 (ChainAt.cons partL583k17h17_201 (ChainAt.cons partL583k17h17_202 (ChainAt.cons partL583k17h17_203 (ChainAt.cons partL583k17h17_204 (ChainAt.cons partL583k17h17_205 (ChainAt.cons partL583k17h17_206 (ChainAt.cons partL583k17h17_207 (ChainAt.cons partL583k17h17_208 (chainL583k17h17_209))))))))))))))

private theorem partL583k17h17_216 : entry false policyL583k17h17 17 17 82094 77089 5 779793 145232 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_217 : entry false policyL583k17h17 17 17 77089 70306 5 688865 145232 1000000 = true := by
  decide +kernel

private theorem partL583k17h17_218 : entry false policyL583k17h17 17 17 70306 58798 5 511713 145232 1000000 = true := by
  decide +kernel

private theorem chainL583k17h17_219 : ChainAt false policyL583k17h17 17 17 58798 145232 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58798) < 145232)

private theorem chainL583k17h17_181 : ChainAt false policyL583k17h17 17 17 82094 109990 1000000 :=
  ChainAt.split (mid:=145232) (ChainAt.cons partL583k17h17_182 (ChainAt.cons partL583k17h17_183 (ChainAt.cons partL583k17h17_184 (ChainAt.cons partL583k17h17_185 (ChainAt.cons partL583k17h17_186 (ChainAt.cons partL583k17h17_187 (ChainAt.cons partL583k17h17_188 (ChainAt.cons partL583k17h17_189 (ChainAt.cons partL583k17h17_190 (ChainAt.cons partL583k17h17_191 (ChainAt.cons partL583k17h17_192 (ChainAt.cons partL583k17h17_193 (ChainAt.cons partL583k17h17_194 (chainL583k17h17_195)))))))))))))) (ChainAt.cons partL583k17h17_216 (ChainAt.cons partL583k17h17_217 (ChainAt.cons partL583k17h17_218 (chainL583k17h17_219))))

private theorem chainL583k17h17_15 : ChainAt false policyL583k17h17 17 17 97892 0 1000000 :=
  ChainAt.split (mid:=109990) (ChainAt.cons partL583k17h17_16 (ChainAt.cons partL583k17h17_17 (ChainAt.cons partL583k17h17_18 (ChainAt.cons partL583k17h17_19 (ChainAt.cons partL583k17h17_20 (ChainAt.cons partL583k17h17_21 (chainL583k17h17_22))))))) (ChainAt.cons partL583k17h17_170 (ChainAt.cons partL583k17h17_171 (ChainAt.cons partL583k17h17_172 (ChainAt.cons partL583k17h17_173 (ChainAt.cons partL583k17h17_174 (ChainAt.cons partL583k17h17_175 (ChainAt.cons partL583k17h17_176 (ChainAt.cons partL583k17h17_177 (ChainAt.cons partL583k17h17_178 (ChainAt.cons partL583k17h17_179 (ChainAt.cons partL583k17h17_180 (chainL583k17h17_181))))))))))))

private theorem chainL583k17h17_13 : ChainAt false policyL583k17h17 17 17 98448 0 1000000 :=
  ChainAt.cons partL583k17h17_13 (ChainAt.cons partL583k17h17_14 (chainL583k17h17_15))

private theorem coverL583k17h17 : Covers false policyL583k17h17 17 17 :=
  ChainAt.cons partL583k17h17_0 (ChainAt.cons partL583k17h17_1 (ChainAt.cons partL583k17h17_2 (ChainAt.cons partL583k17h17_3 (ChainAt.cons partL583k17h17_4 (ChainAt.cons partL583k17h17_5 (ChainAt.cons partL583k17h17_6 (ChainAt.cons partL583k17h17_7 (ChainAt.cons partL583k17h17_8 (ChainAt.cons partL583k17h17_9 (ChainAt.cons partL583k17h17_10 (ChainAt.cons partL583k17h17_11 (ChainAt.cons partL583k17h17_12 (chainL583k17h17_13)))))))))))))

theorem rangeL583k17h17 : Section 583 586 17 17 :=
  section_of (p:=9962) (u:=102547) (P:=40238) coverL583k17h17 tollL583k17h17 gainL583k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
