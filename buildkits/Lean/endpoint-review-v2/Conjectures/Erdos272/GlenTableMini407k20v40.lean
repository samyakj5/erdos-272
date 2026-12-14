module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 20 and 20 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k20v40_1 : entry 407 449 44 16989 102628 20 20 40 254000 248017 5 9 0 0 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_4 : entry 407 449 44 16989 102628 20 20 40 248017 242291 1 8 998527 0 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_6 : entry 407 449 44 16989 102628 20 20 40 242291 237096 1 8 986962 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_7 : entry 407 449 44 16989 102628 20 20 40 237096 233255 1 8 976351 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_8 : entry 407 449 44 16989 102628 20 20 40 233255 228613 2 8 968430 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_9 : entry 407 449 44 16989 102628 20 20 40 228613 224210 2 8 958770 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_10 : entry 407 449 44 16989 102628 20 20 40 224210 217015 5 36784 949517 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_11 : entry 407 449 44 16989 102628 20 20 40 217015 208239 5 47931 934198 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_12 : entry 407 449 44 16989 102628 20 20 40 208239 196951 5 61659 915165 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_13 : entry 407 449 44 16989 102628 20 20 40 196951 182483 5 79537 890084 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_14 : entry 407 449 44 16989 102628 20 20 40 182483 164817 5 102832 856861 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_15 : entry 407 449 44 16989 102628 20 20 40 164817 142625 5 131889 814454 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_16 : entry 407 449 44 16989 102628 20 20 40 142625 115448 5 169417 757815 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_17 : entry 407 449 44 16989 102628 20 20 40 115448 80867 5 217092 682053 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_18 : entry 407 449 44 16989 102628 20 20 40 80867 42490 5 280873 571243 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_19 : entry 407 449 44 16989 102628 20 20 40 42490 318 5 9 414763 0 62500 = true := by
  decide +kernel

private theorem partMini407k20v40_20 : entry 407 449 44 16989 102628 20 20 40 318 0 2 9 38166 0 62500 = true := by
  decide +kernel

private theorem chainMini407k20v40_13 : ChainAt 407 449 44 16989 102628 20 20 40 196951 0 62500 :=
  ChainAt.cons partMini407k20v40_13 (ChainAt.cons partMini407k20v40_14 (ChainAt.cons partMini407k20v40_15 (ChainAt.cons partMini407k20v40_16 (ChainAt.cons partMini407k20v40_17 (ChainAt.cons partMini407k20v40_18 (ChainAt.cons partMini407k20v40_19 (ChainAt.endAt partMini407k20v40_20)))))))

private theorem partMini407k20v40_21 : entry 407 449 44 16989 102628 20 20 40 242291 238003 1 8 985908 62500 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_22 : entry 407 449 44 16989 102628 20 20 40 238003 236044 1 8 976548 62500 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_24 : entry 407 449 44 16989 102628 20 20 40 236044 232808 5 9 972239 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_25 : entry 407 449 44 16989 102628 20 20 40 232808 228370 5 9 965077 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_26 : entry 407 449 44 16989 102628 20 20 40 228370 222340 5 9 955161 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_27 : entry 407 449 44 16989 102628 20 20 40 222340 211459 5 9 941508 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_28 : entry 407 449 44 16989 102628 20 20 40 211459 197501 5 9 916318 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_29 : entry 407 449 44 16989 102628 20 20 40 197501 181013 5 9 882870 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_30 : entry 407 449 44 16989 102628 20 20 40 181013 158958 5 9 841504 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_31 : entry 407 449 44 16989 102628 20 20 40 158958 131382 5 30449 782453 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_32 : entry 407 449 44 16989 102628 20 20 40 131382 96786 5 76542 700952 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_33 : entry 407 449 44 16989 102628 20 20 40 96786 57662 5 137067 580801 62500 93750 = true := by
  decide +kernel

private theorem partMini407k20v40_34 : entry 407 449 44 16989 102628 20 20 40 57662 16280 5 209748 395990 62500 93750 = true := by
  decide +kernel

private theorem chainMini407k20v40_35 : ChainAt 407 449 44 16989 102628 20 20 40 16280 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 16280) < 62500)

private theorem chainMini407k20v40_28 : ChainAt 407 449 44 16989 102628 20 20 40 211459 62500 93750 :=
  ChainAt.cons partMini407k20v40_28 (ChainAt.cons partMini407k20v40_29 (ChainAt.cons partMini407k20v40_30 (ChainAt.cons partMini407k20v40_31 (ChainAt.cons partMini407k20v40_32 (ChainAt.cons partMini407k20v40_33 (ChainAt.cons partMini407k20v40_34 (chainMini407k20v40_35)))))))

private theorem partMini407k20v40_36 : entry 407 449 44 16989 102628 20 20 40 236044 231602 5 9 971159 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_37 : entry 407 449 44 16989 102628 20 20 40 231602 226673 5 9 960945 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_38 : entry 407 449 44 16989 102628 20 20 40 226673 214034 5 9 949469 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_39 : entry 407 449 44 16989 102628 20 20 40 214034 199011 5 9 919309 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_40 : entry 407 449 44 16989 102628 20 20 40 199011 180451 5 9 881956 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_41 : entry 407 449 44 16989 102628 20 20 40 180451 157696 5 9 833199 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_42 : entry 407 449 44 16989 102628 20 20 40 157696 129332 5 9 768614 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_43 : entry 407 449 44 16989 102628 20 20 40 129332 94264 5 24774 678159 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_44 : entry 407 449 44 16989 102628 20 20 40 94264 55314 5 85595 541610 93750 125000 = true := by
  decide +kernel

private theorem partMini407k20v40_45 : entry 407 449 44 16989 102628 20 20 40 55314 12231 5 9 302515 93750 125000 = true := by
  decide +kernel

private theorem chainMini407k20v40_46 : ChainAt 407 449 44 16989 102628 20 20 40 12231 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 12231) < 93750)

private theorem chainMini407k20v40_40 : ChainAt 407 449 44 16989 102628 20 20 40 199011 93750 125000 :=
  ChainAt.cons partMini407k20v40_40 (ChainAt.cons partMini407k20v40_41 (ChainAt.cons partMini407k20v40_42 (ChainAt.cons partMini407k20v40_43 (ChainAt.cons partMini407k20v40_44 (ChainAt.cons partMini407k20v40_45 (chainMini407k20v40_46))))))

private theorem chainMini407k20v40_23 : ChainAt 407 449 44 16989 102628 20 20 40 236044 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partMini407k20v40_24 (ChainAt.cons partMini407k20v40_25 (ChainAt.cons partMini407k20v40_26 (ChainAt.cons partMini407k20v40_27 (chainMini407k20v40_28))))) (ChainAt.cons partMini407k20v40_36 (ChainAt.cons partMini407k20v40_37 (ChainAt.cons partMini407k20v40_38 (ChainAt.cons partMini407k20v40_39 (chainMini407k20v40_40)))))

private theorem chainMini407k20v40_5 : ChainAt 407 449 44 16989 102628 20 20 40 242291 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partMini407k20v40_6 (ChainAt.cons partMini407k20v40_7 (ChainAt.cons partMini407k20v40_8 (ChainAt.cons partMini407k20v40_9 (ChainAt.cons partMini407k20v40_10 (ChainAt.cons partMini407k20v40_11 (ChainAt.cons partMini407k20v40_12 (chainMini407k20v40_13)))))))) (ChainAt.cons partMini407k20v40_21 (ChainAt.cons partMini407k20v40_22 (chainMini407k20v40_23)))

private theorem partMini407k20v40_47 : entry 407 449 44 16989 102628 20 20 40 248017 240169 1 8 997956 125000 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_49 : entry 407 449 44 16989 102628 20 20 40 240169 236053 1 8 979733 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_50 : entry 407 449 44 16989 102628 20 20 40 236053 232164 5 9 970019 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_51 : entry 407 449 44 16989 102628 20 20 40 232164 229002 5 9 960736 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_52 : entry 407 449 44 16989 102628 20 20 40 229002 224939 5 9 953111 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_53 : entry 407 449 44 16989 102628 20 20 40 224939 215265 5 9 943209 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_54 : entry 407 449 44 16989 102628 20 20 40 215265 204278 5 9 919135 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_55 : entry 407 449 44 16989 102628 20 20 40 204278 191701 5 9 890873 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_56 : entry 407 449 44 16989 102628 20 20 40 191701 177217 5 9 857178 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_57 : entry 407 449 44 16989 102628 20 20 40 177217 157900 5 9 816335 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_58 : entry 407 449 44 16989 102628 20 20 40 157900 134998 5 9 757758 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_59 : entry 407 449 44 16989 102628 20 20 40 134998 105575 5 9 680327 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_60 : entry 407 449 44 16989 102628 20 20 40 105575 73600 5 10505 561004 125000 187500 = true := by
  decide +kernel

private theorem partMini407k20v40_61 : entry 407 449 44 16989 102628 20 20 40 73600 34590 5 9 372501 125000 187500 = true := by
  decide +kernel

private theorem chainMini407k20v40_62 : ChainAt 407 449 44 16989 102628 20 20 40 34590 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 34590) < 125000)

private theorem chainMini407k20v40_56 : ChainAt 407 449 44 16989 102628 20 20 40 191701 125000 187500 :=
  ChainAt.cons partMini407k20v40_56 (ChainAt.cons partMini407k20v40_57 (ChainAt.cons partMini407k20v40_58 (ChainAt.cons partMini407k20v40_59 (ChainAt.cons partMini407k20v40_60 (ChainAt.cons partMini407k20v40_61 (chainMini407k20v40_62))))))

private theorem partMini407k20v40_63 : entry 407 449 44 16989 102628 20 20 40 240169 232571 5 9 977930 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_64 : entry 407 449 44 16989 102628 20 20 40 232571 225325 5 9 958402 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_65 : entry 407 449 44 16989 102628 20 20 40 225325 212620 5 9 939304 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_66 : entry 407 449 44 16989 102628 20 20 40 212620 199784 5 9 904589 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_67 : entry 407 449 44 16989 102628 20 20 40 199784 185986 5 9 867712 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_68 : entry 407 449 44 16989 102628 20 20 40 185986 167827 5 9 825689 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_69 : entry 407 449 44 16989 102628 20 20 40 167827 146481 5 9 765730 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_70 : entry 407 449 44 16989 102628 20 20 40 146481 119509 5 9 686065 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_71 : entry 407 449 44 16989 102628 20 20 40 119509 89041 5 9 561743 187500 250000 = true := by
  decide +kernel

private theorem partMini407k20v40_72 : entry 407 449 44 16989 102628 20 20 40 89041 44936 5 9 317751 187500 250000 = true := by
  decide +kernel

private theorem chainMini407k20v40_73 : ChainAt 407 449 44 16989 102628 20 20 40 44936 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44936) < 187500)

private theorem chainMini407k20v40_70 : ChainAt 407 449 44 16989 102628 20 20 40 146481 187500 250000 :=
  ChainAt.cons partMini407k20v40_70 (ChainAt.cons partMini407k20v40_71 (ChainAt.cons partMini407k20v40_72 (chainMini407k20v40_73)))

private theorem chainMini407k20v40_48 : ChainAt 407 449 44 16989 102628 20 20 40 240169 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partMini407k20v40_49 (ChainAt.cons partMini407k20v40_50 (ChainAt.cons partMini407k20v40_51 (ChainAt.cons partMini407k20v40_52 (ChainAt.cons partMini407k20v40_53 (ChainAt.cons partMini407k20v40_54 (ChainAt.cons partMini407k20v40_55 (chainMini407k20v40_56)))))))) (ChainAt.cons partMini407k20v40_63 (ChainAt.cons partMini407k20v40_64 (ChainAt.cons partMini407k20v40_65 (ChainAt.cons partMini407k20v40_66 (ChainAt.cons partMini407k20v40_67 (ChainAt.cons partMini407k20v40_68 (ChainAt.cons partMini407k20v40_69 (chainMini407k20v40_70))))))))

private theorem chainMini407k20v40_3 : ChainAt 407 449 44 16989 102628 20 20 40 248017 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partMini407k20v40_4 (chainMini407k20v40_5)) (ChainAt.cons partMini407k20v40_47 (chainMini407k20v40_48))

private theorem partMini407k20v40_74 : entry 407 449 44 16989 102628 20 20 40 248017 225848 5 9 997194 250000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_75 : entry 407 449 44 16989 102628 20 20 40 225848 215070 5 9 935063 250000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_76 : entry 407 449 44 16989 102628 20 20 40 215070 211982 5 9 902716 250000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_77 : entry 407 449 44 16989 102628 20 20 40 211982 209611 5 9 893147 250000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_79 : entry 407 449 44 16989 102628 20 20 40 209611 200246 5 9 885702 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_80 : entry 407 449 44 16989 102628 20 20 40 200246 191203 5 9 855397 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_81 : entry 407 449 44 16989 102628 20 20 40 191203 179342 5 9 824612 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_82 : entry 407 449 44 16989 102628 20 20 40 179342 163596 5 9 781526 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_83 : entry 407 449 44 16989 102628 20 20 40 163596 142736 5 9 718209 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_84 : entry 407 449 44 16989 102628 20 20 40 142736 116886 5 9 617800 250000 375000 = true := by
  decide +kernel

private theorem partMini407k20v40_85 : entry 407 449 44 16989 102628 20 20 40 116886 76530 5 9 425833 250000 375000 = true := by
  decide +kernel

private theorem chainMini407k20v40_86 : ChainAt 407 449 44 16989 102628 20 20 40 76530 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 76530) < 250000)

private theorem chainMini407k20v40_84 : ChainAt 407 449 44 16989 102628 20 20 40 142736 250000 375000 :=
  ChainAt.cons partMini407k20v40_84 (ChainAt.cons partMini407k20v40_85 (chainMini407k20v40_86))

private theorem partMini407k20v40_87 : entry 407 449 44 16989 102628 20 20 40 209611 193725 5 9 856112 375000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_88 : entry 407 449 44 16989 102628 20 20 40 193725 171212 5 9 784348 375000 500000 = true := by
  decide +kernel

private theorem partMini407k20v40_89 : entry 407 449 44 16989 102628 20 20 40 171212 139664 5 9 652224 375000 500000 = true := by
  decide +kernel

private theorem chainMini407k20v40_90 : ChainAt 407 449 44 16989 102628 20 20 40 139664 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 139664) < 375000)

private theorem chainMini407k20v40_78 : ChainAt 407 449 44 16989 102628 20 20 40 209611 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partMini407k20v40_79 (ChainAt.cons partMini407k20v40_80 (ChainAt.cons partMini407k20v40_81 (ChainAt.cons partMini407k20v40_82 (ChainAt.cons partMini407k20v40_83 (chainMini407k20v40_84)))))) (ChainAt.cons partMini407k20v40_87 (ChainAt.cons partMini407k20v40_88 (ChainAt.cons partMini407k20v40_89 (chainMini407k20v40_90))))

private theorem chainMini407k20v40_2 : ChainAt 407 449 44 16989 102628 20 20 40 248017 0 500000 :=
  ChainAt.split (mid:=250000) (chainMini407k20v40_3) (ChainAt.cons partMini407k20v40_74 (ChainAt.cons partMini407k20v40_75 (ChainAt.cons partMini407k20v40_76 (ChainAt.cons partMini407k20v40_77 (chainMini407k20v40_78)))))

private theorem partMini407k20v40_91 : entry 407 449 44 16989 102628 20 20 40 254000 230837 5 9 0 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k20v40_92 : entry 407 449 44 16989 102628 20 20 40 230837 206597 5 9 918851 500000 1000000 = true := by
  decide +kernel

private theorem partMini407k20v40_93 : entry 407 449 44 16989 102628 20 20 40 206597 174010 5 9 778884 500000 1000000 = true := by
  decide +kernel

private theorem chainMini407k20v40_94 : ChainAt 407 449 44 16989 102628 20 20 40 174010 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 174010) < 500000)

private theorem chainMini407k20v40_0 : ChainAt 407 449 44 16989 102628 20 20 40 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partMini407k20v40_1 (chainMini407k20v40_2)) (ChainAt.cons partMini407k20v40_91 (ChainAt.cons partMini407k20v40_92 (ChainAt.cons partMini407k20v40_93 (chainMini407k20v40_94))))

theorem coverMini407k20v40 : Covers 407 449 44 16989 102628 20 20 40 :=
  chainMini407k20v40_0


private theorem gainMini407k20v40 : WorstPoint.Gram.checkGain false 20 35064 407 43 = true := by
  decide +kernel

private theorem tollMini407k20v40 : PairRay.CrestPrime.toll 407 449 20 449 ≤ 16989*407 := by
  decide +kernel

theorem rangeMini407k20v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 20 ≤ Y.card) (hY : Y.card ≤ 20) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=20) (H:=20) (p:=16989) (L:=102628) (m:=44) (v:=40) (P:=35064)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k20v40 (by decide) gainMini407k20v40
    (by decide) (by decide) coverMini407k20v40

end Conjectures.Erdos272.ShortBound.Glen
