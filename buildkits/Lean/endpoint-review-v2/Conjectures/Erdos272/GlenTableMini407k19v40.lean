module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 19 and 19 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k19v40_1 : entry 407 449 44 16634 102072 19 19 40 254000 240545 1 8 0 0 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_3 : entry 407 449 44 16634 102072 19 19 40 240545 232431 1 8 983408 0 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_4 : entry 407 449 44 16634 102072 19 19 40 232431 229980 1 8 966722 0 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_6 : entry 407 449 44 16634 102072 19 19 40 229980 223740 1 8 961625 0 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_7 : entry 407 449 44 16634 102072 19 19 40 223740 219837 1 8 948524 0 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_8 : entry 407 449 44 16634 102072 19 19 40 219837 217631 1 8 940236 0 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_10 : entry 407 449 44 16634 102072 19 19 40 217631 204032 2 8 935519 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_11 : entry 407 449 44 16634 102072 19 19 40 204032 189364 2 8 905899 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_12 : entry 407 449 44 16634 102072 19 19 40 189364 174650 2 8 872820 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_13 : entry 407 449 44 16634 102072 19 19 40 174650 161121 2 8 838323 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_14 : entry 407 449 44 16634 102072 19 19 40 161121 150641 3 8 805298 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_15 : entry 407 449 44 16634 102072 19 19 40 150641 141331 3 8 778750 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_16 : entry 407 449 44 16634 102072 19 19 40 141331 131532 5 174702 754381 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_17 : entry 407 449 44 16634 102072 19 19 40 131532 118536 5 191742 727847 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_18 : entry 407 449 44 16634 102072 19 19 40 118536 99865 5 214742 691082 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_19 : entry 407 449 44 16634 102072 19 19 40 99865 75544 5 248638 634529 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_20 : entry 407 449 44 16634 102072 19 19 40 75544 47281 5 294449 552206 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_21 : entry 407 449 44 16634 102072 19 19 40 47281 14528 5 9 437384 0 62500 = true := by
  decide +kernel

private theorem partMini407k19v40_22 : entry 407 449 44 16634 102072 19 19 40 14528 0 4 9 243565 0 62500 = true := by
  decide +kernel

private theorem chainMini407k19v40_13 : ChainAt 407 449 44 16634 102072 19 19 40 174650 0 62500 :=
  ChainAt.cons partMini407k19v40_13 (ChainAt.cons partMini407k19v40_14 (ChainAt.cons partMini407k19v40_15 (ChainAt.cons partMini407k19v40_16 (ChainAt.cons partMini407k19v40_17 (ChainAt.cons partMini407k19v40_18 (ChainAt.cons partMini407k19v40_19 (ChainAt.cons partMini407k19v40_20 (ChainAt.cons partMini407k19v40_21 (ChainAt.endAt partMini407k19v40_22)))))))))

private theorem partMini407k19v40_23 : entry 407 449 44 16634 102072 19 19 40 217631 209888 2 7 930697 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_24 : entry 407 449 44 16634 102072 19 19 40 209888 201663 2 8 912620 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_25 : entry 407 449 44 16634 102072 19 19 40 201663 192889 2 8 892985 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_26 : entry 407 449 44 16634 102072 19 19 40 192889 183587 2 8 871513 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_27 : entry 407 449 44 16634 102072 19 19 40 183587 175692 2 8 848106 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_28 : entry 407 449 44 16634 102072 19 19 40 175692 168507 2 8 827676 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_29 : entry 407 449 44 16634 102072 19 19 40 168507 163753 2 8 808596 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_30 : entry 407 449 44 16634 102072 19 19 40 163753 159436 3 8 795698 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_31 : entry 407 449 44 16634 102072 19 19 40 159436 155891 3 8 783784 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_32 : entry 407 449 44 16634 102072 19 19 40 155891 150727 5 38415 773852 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_33 : entry 407 449 44 16634 102072 19 19 40 150727 144463 5 46970 759129 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_34 : entry 407 449 44 16634 102072 19 19 40 144463 136416 5 57429 740839 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_35 : entry 407 449 44 16634 102072 19 19 40 136416 124143 5 71001 716591 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_36 : entry 407 449 44 16634 102072 19 19 40 124143 108549 5 92007 677763 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_37 : entry 407 449 44 16634 102072 19 19 40 108549 89464 5 119261 624556 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_38 : entry 407 449 44 16634 102072 19 19 40 89464 67057 5 153537 551583 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_39 : entry 407 449 44 16634 102072 19 19 40 67057 41488 5 9 448581 62500 125000 = true := by
  decide +kernel

private theorem partMini407k19v40_40 : entry 407 449 44 16634 102072 19 19 40 41488 3572 5 9 276798 62500 125000 = true := by
  decide +kernel

private theorem chainMini407k19v40_41 : ChainAt 407 449 44 16634 102072 19 19 40 3572 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 3572) < 62500)

private theorem chainMini407k19v40_40 : ChainAt 407 449 44 16634 102072 19 19 40 41488 62500 125000 :=
  ChainAt.cons partMini407k19v40_40 (chainMini407k19v40_41)

private theorem chainMini407k19v40_26 : ChainAt 407 449 44 16634 102072 19 19 40 192889 62500 125000 :=
  ChainAt.cons partMini407k19v40_26 (ChainAt.cons partMini407k19v40_27 (ChainAt.cons partMini407k19v40_28 (ChainAt.cons partMini407k19v40_29 (ChainAt.cons partMini407k19v40_30 (ChainAt.cons partMini407k19v40_31 (ChainAt.cons partMini407k19v40_32 (ChainAt.cons partMini407k19v40_33 (ChainAt.cons partMini407k19v40_34 (ChainAt.cons partMini407k19v40_35 (ChainAt.cons partMini407k19v40_36 (ChainAt.cons partMini407k19v40_37 (ChainAt.cons partMini407k19v40_38 (ChainAt.cons partMini407k19v40_39 (chainMini407k19v40_40))))))))))))))

private theorem chainMini407k19v40_9 : ChainAt 407 449 44 16634 102072 19 19 40 217631 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partMini407k19v40_10 (ChainAt.cons partMini407k19v40_11 (ChainAt.cons partMini407k19v40_12 (chainMini407k19v40_13)))) (ChainAt.cons partMini407k19v40_23 (ChainAt.cons partMini407k19v40_24 (ChainAt.cons partMini407k19v40_25 (chainMini407k19v40_26))))

private theorem partMini407k19v40_42 : entry 407 449 44 16634 102072 19 19 40 229980 223733 1 8 955477 125000 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_43 : entry 407 449 44 16634 102072 19 19 40 223733 221507 1 8 940247 125000 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_45 : entry 407 449 44 16634 102072 19 19 40 221507 217309 1 8 934751 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_46 : entry 407 449 44 16634 102072 19 19 40 217309 209695 2 7 924282 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_47 : entry 407 449 44 16634 102072 19 19 40 209695 200840 2 8 904935 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_48 : entry 407 449 44 16634 102072 19 19 40 200840 192071 2 8 881811 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_49 : entry 407 449 44 16634 102072 19 19 40 192071 185338 2 8 858191 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_50 : entry 407 449 44 16634 102072 19 19 40 185338 179043 2 8 839524 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_51 : entry 407 449 44 16634 102072 19 19 40 179043 173345 2 8 821616 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_52 : entry 407 449 44 16634 102072 19 19 40 173345 170601 2 8 805000 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_53 : entry 407 449 44 16634 102072 19 19 40 170601 167765 2 8 796850 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_54 : entry 407 449 44 16634 102072 19 19 40 167765 164833 5 9 788322 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_55 : entry 407 449 44 16634 102072 19 19 40 164833 161279 5 9 779388 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_56 : entry 407 449 44 16634 102072 19 19 40 161279 156913 5 9 768391 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_57 : entry 407 449 44 16634 102072 19 19 40 156913 151563 5 9 754619 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_58 : entry 407 449 44 16634 102072 19 19 40 151563 142551 5 9 737318 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_59 : entry 407 449 44 16634 102072 19 19 40 142551 130918 5 9 707008 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_60 : entry 407 449 44 16634 102072 19 19 40 130918 116286 5 9 665364 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_61 : entry 407 449 44 16634 102072 19 19 40 116286 98806 5 9 607885 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_62 : entry 407 449 44 16634 102072 19 19 40 98806 78568 5 25381 528560 125000 187500 = true := by
  decide +kernel

private theorem partMini407k19v40_63 : entry 407 449 44 16634 102072 19 19 40 78568 52166 5 9 410161 125000 187500 = true := by
  decide +kernel

private theorem chainMini407k19v40_64 : ChainAt 407 449 44 16634 102072 19 19 40 52166 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 52166) < 125000)

private theorem chainMini407k19v40_63 : ChainAt 407 449 44 16634 102072 19 19 40 78568 125000 187500 :=
  ChainAt.cons partMini407k19v40_63 (chainMini407k19v40_64)

private theorem chainMini407k19v40_49 : ChainAt 407 449 44 16634 102072 19 19 40 192071 125000 187500 :=
  ChainAt.cons partMini407k19v40_49 (ChainAt.cons partMini407k19v40_50 (ChainAt.cons partMini407k19v40_51 (ChainAt.cons partMini407k19v40_52 (ChainAt.cons partMini407k19v40_53 (ChainAt.cons partMini407k19v40_54 (ChainAt.cons partMini407k19v40_55 (ChainAt.cons partMini407k19v40_56 (ChainAt.cons partMini407k19v40_57 (ChainAt.cons partMini407k19v40_58 (ChainAt.cons partMini407k19v40_59 (ChainAt.cons partMini407k19v40_60 (ChainAt.cons partMini407k19v40_61 (ChainAt.cons partMini407k19v40_62 (chainMini407k19v40_63))))))))))))))

private theorem partMini407k19v40_65 : entry 407 449 44 16634 102072 19 19 40 221507 211467 1 7 929043 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_66 : entry 407 449 44 16634 102072 19 19 40 211467 200781 2 8 901354 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_67 : entry 407 449 44 16634 102072 19 19 40 200781 192129 2 8 870647 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_68 : entry 407 449 44 16634 102072 19 19 40 192129 185619 2 8 844731 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_69 : entry 407 449 44 16634 102072 19 19 40 185619 180070 2 8 824534 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_70 : entry 407 449 44 16634 102072 19 19 40 180070 175722 2 8 806796 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_71 : entry 407 449 44 16634 102072 19 19 40 175722 171278 2 8 792532 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_72 : entry 407 449 44 16634 102072 19 19 40 171278 168605 5 9 777596 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_73 : entry 407 449 44 16634 102072 19 19 40 168605 165842 5 9 768426 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_74 : entry 407 449 44 16634 102072 19 19 40 165842 160838 5 9 758792 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_75 : entry 407 449 44 16634 102072 19 19 40 160838 153459 5 9 740916 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_76 : entry 407 449 44 16634 102072 19 19 40 153459 144380 5 9 713443 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_77 : entry 407 449 44 16634 102072 19 19 40 144380 133410 5 9 677521 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_78 : entry 407 449 44 16634 102072 19 19 40 133410 119867 5 9 630223 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_79 : entry 407 449 44 16634 102072 19 19 40 119867 103592 5 9 563664 187500 250000 = true := by
  decide +kernel

private theorem partMini407k19v40_80 : entry 407 449 44 16634 102072 19 19 40 103592 82263 5 9 462992 187500 250000 = true := by
  decide +kernel

private theorem chainMini407k19v40_81 : ChainAt 407 449 44 16634 102072 19 19 40 82263 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 82263) < 187500)

private theorem chainMini407k19v40_69 : ChainAt 407 449 44 16634 102072 19 19 40 185619 187500 250000 :=
  ChainAt.cons partMini407k19v40_69 (ChainAt.cons partMini407k19v40_70 (ChainAt.cons partMini407k19v40_71 (ChainAt.cons partMini407k19v40_72 (ChainAt.cons partMini407k19v40_73 (ChainAt.cons partMini407k19v40_74 (ChainAt.cons partMini407k19v40_75 (ChainAt.cons partMini407k19v40_76 (ChainAt.cons partMini407k19v40_77 (ChainAt.cons partMini407k19v40_78 (ChainAt.cons partMini407k19v40_79 (ChainAt.cons partMini407k19v40_80 (chainMini407k19v40_81))))))))))))

private theorem chainMini407k19v40_44 : ChainAt 407 449 44 16634 102072 19 19 40 221507 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partMini407k19v40_45 (ChainAt.cons partMini407k19v40_46 (ChainAt.cons partMini407k19v40_47 (ChainAt.cons partMini407k19v40_48 (chainMini407k19v40_49))))) (ChainAt.cons partMini407k19v40_65 (ChainAt.cons partMini407k19v40_66 (ChainAt.cons partMini407k19v40_67 (ChainAt.cons partMini407k19v40_68 (chainMini407k19v40_69)))))

private theorem chainMini407k19v40_5 : ChainAt 407 449 44 16634 102072 19 19 40 229980 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partMini407k19v40_6 (ChainAt.cons partMini407k19v40_7 (ChainAt.cons partMini407k19v40_8 (chainMini407k19v40_9)))) (ChainAt.cons partMini407k19v40_42 (ChainAt.cons partMini407k19v40_43 (chainMini407k19v40_44)))

private theorem partMini407k19v40_82 : entry 407 449 44 16634 102072 19 19 40 240545 227649 1 8 976848 250000 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_83 : entry 407 449 44 16634 102072 19 19 40 227649 225142 1 8 940320 250000 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_85 : entry 407 449 44 16634 102072 19 19 40 225142 221105 1 8 932991 250000 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_86 : entry 407 449 44 16634 102072 19 19 40 221105 210321 1 8 921021 250000 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_87 : entry 407 449 44 16634 102072 19 19 40 210321 207270 1 8 887941 250000 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_89 : entry 407 449 44 16634 102072 19 19 40 207270 198018 2 8 878264 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_90 : entry 407 449 44 16634 102072 19 19 40 198018 190343 2 8 847960 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_91 : entry 407 449 44 16634 102072 19 19 40 190343 183356 2 8 821598 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_92 : entry 407 449 44 16634 102072 19 19 40 183356 178745 2 8 796489 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_93 : entry 407 449 44 16634 102072 19 19 40 178745 174422 2 8 779264 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_94 : entry 407 449 44 16634 102072 19 19 40 174422 167674 5 9 762587 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_95 : entry 407 449 44 16634 102072 19 19 40 167674 159300 5 9 735404 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_96 : entry 407 449 44 16634 102072 19 19 40 159300 148851 5 9 699379 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_97 : entry 407 449 44 16634 102072 19 19 40 148851 136558 5 9 649872 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_98 : entry 407 449 44 16634 102072 19 19 40 136558 120962 5 9 582246 250000 312500 = true := by
  decide +kernel

private theorem partMini407k19v40_99 : entry 407 449 44 16634 102072 19 19 40 120962 97222 5 9 467786 250000 312500 = true := by
  decide +kernel

private theorem chainMini407k19v40_100 : ChainAt 407 449 44 16634 102072 19 19 40 97222 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 97222) < 250000)

private theorem chainMini407k19v40_92 : ChainAt 407 449 44 16634 102072 19 19 40 183356 250000 312500 :=
  ChainAt.cons partMini407k19v40_92 (ChainAt.cons partMini407k19v40_93 (ChainAt.cons partMini407k19v40_94 (ChainAt.cons partMini407k19v40_95 (ChainAt.cons partMini407k19v40_96 (ChainAt.cons partMini407k19v40_97 (ChainAt.cons partMini407k19v40_98 (ChainAt.cons partMini407k19v40_99 (chainMini407k19v40_100))))))))

private theorem partMini407k19v40_101 : entry 407 449 44 16634 102072 19 19 40 207270 198366 2 8 864306 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_102 : entry 407 449 44 16634 102072 19 19 40 198366 190323 2 8 830869 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_103 : entry 407 449 44 16634 102072 19 19 40 190323 182682 2 8 798682 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_104 : entry 407 449 44 16634 102072 19 19 40 182682 175661 5 9 765982 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_105 : entry 407 449 44 16634 102072 19 19 40 175661 166570 5 9 733689 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_106 : entry 407 449 44 16634 102072 19 19 40 166570 155707 5 9 687742 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_107 : entry 407 449 44 16634 102072 19 19 40 155707 141798 5 9 624006 312500 375000 = true := by
  decide +kernel

private theorem partMini407k19v40_108 : entry 407 449 44 16634 102072 19 19 40 141798 119559 5 9 514621 312500 375000 = true := by
  decide +kernel

private theorem chainMini407k19v40_109 : ChainAt 407 449 44 16634 102072 19 19 40 119559 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 119559) < 312500)

private theorem chainMini407k19v40_104 : ChainAt 407 449 44 16634 102072 19 19 40 182682 312500 375000 :=
  ChainAt.cons partMini407k19v40_104 (ChainAt.cons partMini407k19v40_105 (ChainAt.cons partMini407k19v40_106 (ChainAt.cons partMini407k19v40_107 (ChainAt.cons partMini407k19v40_108 (chainMini407k19v40_109)))))

private theorem chainMini407k19v40_88 : ChainAt 407 449 44 16634 102072 19 19 40 207270 250000 375000 :=
  ChainAt.split (mid:=312500) (ChainAt.cons partMini407k19v40_89 (ChainAt.cons partMini407k19v40_90 (ChainAt.cons partMini407k19v40_91 (chainMini407k19v40_92)))) (ChainAt.cons partMini407k19v40_101 (ChainAt.cons partMini407k19v40_102 (ChainAt.cons partMini407k19v40_103 (chainMini407k19v40_104))))

private theorem partMini407k19v40_110 : entry 407 449 44 16634 102072 19 19 40 225142 210191 1 8 917124 375000 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_111 : entry 407 449 44 16634 102072 19 19 40 210191 205956 1 8 858530 375000 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_112 : entry 407 449 44 16634 102072 19 19 40 205956 203713 2 8 840587 375000 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_114 : entry 407 449 44 16634 102072 19 19 40 203713 194044 2 8 830796 375000 437500 = true := by
  decide +kernel

private theorem partMini407k19v40_115 : entry 407 449 44 16634 102072 19 19 40 194044 183495 2 8 785913 375000 437500 = true := by
  decide +kernel

private theorem partMini407k19v40_116 : entry 407 449 44 16634 102072 19 19 40 183495 172883 5 9 730495 375000 437500 = true := by
  decide +kernel

private theorem partMini407k19v40_117 : entry 407 449 44 16634 102072 19 19 40 172883 159871 5 9 664131 375000 437500 = true := by
  decide +kernel

private theorem partMini407k19v40_118 : entry 407 449 44 16634 102072 19 19 40 159871 137768 5 9 551020 375000 437500 = true := by
  decide +kernel

private theorem chainMini407k19v40_119 : ChainAt 407 449 44 16634 102072 19 19 40 137768 375000 437500 :=
  ChainAt.close (by decide +kernel : min 437500 (Maple.exteriorCost 137768) < 375000)

private theorem chainMini407k19v40_117 : ChainAt 407 449 44 16634 102072 19 19 40 172883 375000 437500 :=
  ChainAt.cons partMini407k19v40_117 (ChainAt.cons partMini407k19v40_118 (chainMini407k19v40_119))

private theorem partMini407k19v40_120 : entry 407 449 44 16634 102072 19 19 40 203713 189444 2 8 802296 437500 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_121 : entry 407 449 44 16634 102072 19 19 40 189444 176114 5 9 712365 437500 500000 = true := by
  decide +kernel

private theorem partMini407k19v40_122 : entry 407 449 44 16634 102072 19 19 40 176114 153137 5 9 584438 437500 500000 = true := by
  decide +kernel

private theorem chainMini407k19v40_123 : ChainAt 407 449 44 16634 102072 19 19 40 153137 437500 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 153137) < 437500)

private theorem chainMini407k19v40_113 : ChainAt 407 449 44 16634 102072 19 19 40 203713 375000 500000 :=
  ChainAt.split (mid:=437500) (ChainAt.cons partMini407k19v40_114 (ChainAt.cons partMini407k19v40_115 (ChainAt.cons partMini407k19v40_116 (chainMini407k19v40_117)))) (ChainAt.cons partMini407k19v40_120 (ChainAt.cons partMini407k19v40_121 (ChainAt.cons partMini407k19v40_122 (chainMini407k19v40_123))))

private theorem chainMini407k19v40_84 : ChainAt 407 449 44 16634 102072 19 19 40 225142 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partMini407k19v40_85 (ChainAt.cons partMini407k19v40_86 (ChainAt.cons partMini407k19v40_87 (chainMini407k19v40_88)))) (ChainAt.cons partMini407k19v40_110 (ChainAt.cons partMini407k19v40_111 (ChainAt.cons partMini407k19v40_112 (chainMini407k19v40_113))))

private theorem chainMini407k19v40_2 : ChainAt 407 449 44 16634 102072 19 19 40 240545 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partMini407k19v40_3 (ChainAt.cons partMini407k19v40_4 (chainMini407k19v40_5))) (ChainAt.cons partMini407k19v40_82 (ChainAt.cons partMini407k19v40_83 (chainMini407k19v40_84)))

private theorem partMini407k19v40_124 : entry 407 449 44 16634 102072 19 19 40 254000 230844 1 8 0 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k19v40_125 : entry 407 449 44 16634 102072 19 19 40 230844 212005 1 8 918885 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k19v40_126 : entry 407 449 44 16634 102072 19 19 40 212005 199149 2 8 815582 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k19v40_127 : entry 407 449 44 16634 102072 19 19 40 199149 179426 2 8 718362 500000 1000000 = true := by
  decide +kernel

private theorem chainMini407k19v40_128 : ChainAt 407 449 44 16634 102072 19 19 40 179426 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 179426) < 500000)

private theorem chainMini407k19v40_0 : ChainAt 407 449 44 16634 102072 19 19 40 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partMini407k19v40_1 (chainMini407k19v40_2)) (ChainAt.cons partMini407k19v40_124 (ChainAt.cons partMini407k19v40_125 (ChainAt.cons partMini407k19v40_126 (ChainAt.cons partMini407k19v40_127 (chainMini407k19v40_128)))))

theorem coverMini407k19v40 : Covers 407 449 44 16634 102072 19 19 40 :=
  chainMini407k19v40_0


private theorem gainMini407k19v40 : WorstPoint.Gram.checkGain false 19 34066 407 43 = true := by
  decide +kernel

private theorem tollMini407k19v40 : PairRay.CrestPrime.toll 407 449 19 449 ≤ 16634*407 := by
  decide +kernel

theorem rangeMini407k19v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 19 ≤ Y.card) (hY : Y.card ≤ 19) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=19) (H:=19) (p:=16634) (L:=102072) (m:=44) (v:=40) (P:=34066)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k19v40 (by decide) gainMini407k19v40
    (by decide) (by decide) coverMini407k19v40

end Conjectures.Erdos272.ShortBound.Glen
