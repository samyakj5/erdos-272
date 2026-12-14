module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k21h21 : Mid.Policy := ⟨575, 631, 8, 5, 12430, 100193, false⟩

private theorem gainW575k21h21 : WorstPoint.Gram.checkGain false 21 41024 575 57 = true := by
  decide +kernel

private theorem tollW575k21h21 : WorstPoint.crestToll policyW575k21h21 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k21h21_0 : entry false policyW575k21h21 21 21 254000 202963 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_2 : entry false policyW575k21h21 21 21 202963 189800 5 1805569 0 283120 = true := by
  decide +kernel

private theorem partW575k21h21_3 : entry false policyW575k21h21 21 21 189800 187424 5 1746153 0 283120 = true := by
  decide +kernel

private theorem partW575k21h21_4 : entry false policyW575k21h21 21 21 187424 186971 5 1735211 0 283120 = true := by
  decide +kernel

private theorem partW575k21h21_6 : entry false policyW575k21h21 21 21 186971 178142 5 1733117 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_7 : entry false policyW575k21h21 21 21 178142 171732 5 295499987284 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_8 : entry false policyW575k21h21 21 21 171732 165913 5 317225978358 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_9 : entry false policyW575k21h21 21 21 165913 160635 5 337123969930 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_10 : entry false policyW575k21h21 21 21 160635 155665 5 355319962000 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_11 : entry false policyW575k21h21 21 21 155665 151246 5 372585954272 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_12 : entry false policyW575k21h21 21 21 151246 146949 5 388047947172 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_13 : entry false policyW575k21h21 21 21 146949 143053 5 403185940052 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_14 : entry false policyW575k21h21 21 21 143053 139277 5 416997933400 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_15 : entry false policyW575k21h21 21 21 139277 135669 5 430465926768 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_16 : entry false policyW575k21h21 21 21 135669 132386 5 443409920250 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_17 : entry false policyW575k21h21 21 21 132386 129282 5 455255914160 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_18 : entry false policyW575k21h21 21 21 129282 126329 5 466511908254 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_19 : entry false policyW575k21h21 21 21 126329 123513 5 477275902496 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_20 : entry false policyW575k21h21 21 21 123513 117257 5 487589896876 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_21 : entry false policyW575k21h21 21 21 117257 109428 5 510679883902 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_22 : entry false policyW575k21h21 21 21 109428 100792 5 539929866636 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_23 : entry false policyW575k21h21 21 21 100792 91693 5 572665846086 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_24 : entry false policyW575k21h21 21 21 91693 80768 5 1214746 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_25 : entry false policyW575k21h21 21 21 80768 67551 5 1140300 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_26 : entry false policyW575k21h21 21 21 67551 51410 5 1043134 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_27 : entry false policyW575k21h21 21 21 51410 28307 5 910462 0 141560 = true := by
  decide +kernel

private theorem partW575k21h21_28 : entry false policyW575k21h21 21 21 28307 0 3 676498 0 141560 = true := by
  decide +kernel

private theorem chainW575k21h21_27 : ChainAt false policyW575k21h21 21 21 51410 0 141560 :=
  ChainAt.cons partW575k21h21_27 (ChainAt.endAt partW575k21h21_28)

private theorem chainW575k21h21_13 : ChainAt false policyW575k21h21 21 21 146949 0 141560 :=
  ChainAt.cons partW575k21h21_13 (ChainAt.cons partW575k21h21_14 (ChainAt.cons partW575k21h21_15 (ChainAt.cons partW575k21h21_16 (ChainAt.cons partW575k21h21_17 (ChainAt.cons partW575k21h21_18 (ChainAt.cons partW575k21h21_19 (ChainAt.cons partW575k21h21_20 (ChainAt.cons partW575k21h21_21 (ChainAt.cons partW575k21h21_22 (ChainAt.cons partW575k21h21_23 (ChainAt.cons partW575k21h21_24 (ChainAt.cons partW575k21h21_25 (ChainAt.cons partW575k21h21_26 (chainW575k21h21_27))))))))))))))

private theorem partW575k21h21_29 : entry false policyW575k21h21 21 21 186971 185022 5 1679189 141560 283120 = true := by
  decide +kernel

private theorem partW575k21h21_30 : entry false policyW575k21h21 21 21 185022 184525 5 1667947 141560 283120 = true := by
  decide +kernel

private theorem partW575k21h21_31 : entry false policyW575k21h21 21 21 184525 182960 5 1665065 141560 283120 = true := by
  decide +kernel

private theorem partW575k21h21_32 : entry false policyW575k21h21 21 21 182960 182384 5 1655951 141560 283120 = true := by
  decide +kernel

private theorem partW575k21h21_34 : entry false policyW575k21h21 21 21 182384 176996 5 1652582 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_35 : entry false policyW575k21h21 21 21 176996 172079 5 1620652 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_36 : entry false policyW575k21h21 21 21 172079 167414 5 1590832 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_37 : entry false policyW575k21h21 21 21 167414 163005 5 1561896 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_38 : entry false policyW575k21h21 21 21 163005 158802 5 1533930 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_39 : entry false policyW575k21h21 21 21 158802 154713 5 1506676 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_40 : entry false policyW575k21h21 21 21 154713 149033 5 1479562 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_41 : entry false policyW575k21h21 21 21 149033 142644 5 1440842 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_42 : entry false policyW575k21h21 21 21 142644 135919 5 1395676 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_43 : entry false policyW575k21h21 21 21 135919 128980 5 1346056 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_44 : entry false policyW575k21h21 21 21 128980 121699 5 1292294 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_45 : entry false policyW575k21h21 21 21 121699 113972 5 1232602 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_46 : entry false policyW575k21h21 21 21 113972 105483 5 13137177964 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_47 : entry false policyW575k21h21 21 21 105483 95613 5 1083754 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_48 : entry false policyW575k21h21 21 21 95613 83076 5 977634 141560 212340 = true := by
  decide +kernel

private theorem partW575k21h21_49 : entry false policyW575k21h21 21 21 83076 64592 5 812838 141560 212340 = true := by
  decide +kernel

private theorem chainW575k21h21_50 : ChainAt false policyW575k21h21 21 21 64592 141560 212340 :=
  ChainAt.close (by decide +kernel : min 212340 (Maple.exteriorCost 64592) < 141560)

private theorem chainW575k21h21_36 : ChainAt false policyW575k21h21 21 21 172079 141560 212340 :=
  ChainAt.cons partW575k21h21_36 (ChainAt.cons partW575k21h21_37 (ChainAt.cons partW575k21h21_38 (ChainAt.cons partW575k21h21_39 (ChainAt.cons partW575k21h21_40 (ChainAt.cons partW575k21h21_41 (ChainAt.cons partW575k21h21_42 (ChainAt.cons partW575k21h21_43 (ChainAt.cons partW575k21h21_44 (ChainAt.cons partW575k21h21_45 (ChainAt.cons partW575k21h21_46 (ChainAt.cons partW575k21h21_47 (ChainAt.cons partW575k21h21_48 (ChainAt.cons partW575k21h21_49 (chainW575k21h21_50))))))))))))))

private theorem partW575k21h21_51 : entry false policyW575k21h21 21 21 182384 179959 5 1611312 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_52 : entry false policyW575k21h21 21 21 179959 177786 5 1594800 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_53 : entry false policyW575k21h21 21 21 177786 175839 5 1579802 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_54 : entry false policyW575k21h21 21 21 175839 173971 5 1566196 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_55 : entry false policyW575k21h21 21 21 173971 172262 5 1552988 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_56 : entry false policyW575k21h21 21 21 172262 170236 5 1540766 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_57 : entry false policyW575k21h21 21 21 170236 167450 5 1526102 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_58 : entry false policyW575k21h21 21 21 167450 164157 5 1505610 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_59 : entry false policyW575k21h21 21 21 164157 160694 5 1480876 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_60 : entry false policyW575k21h21 21 21 160694 157053 5 1454220 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_61 : entry false policyW575k21h21 21 21 157053 153395 5 1425428 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_62 : entry false policyW575k21h21 21 21 153395 149585 5 1395638 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_63 : entry false policyW575k21h21 21 21 149585 145715 5 1363602 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_64 : entry false policyW575k21h21 21 21 145715 141723 5 1329896 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_65 : entry false policyW575k21h21 21 21 141723 137318 5 1293756 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_66 : entry false policyW575k21h21 21 21 137318 132707 5 1252036 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_67 : entry false policyW575k21h21 21 21 132707 127750 5 1205974 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_68 : entry false policyW575k21h21 21 21 127750 122208 5 1153196 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_69 : entry false policyW575k21h21 21 21 122208 115890 5 1089222 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_70 : entry false policyW575k21h21 21 21 115890 106234 5 1007736 212340 283120 = true := by
  decide +kernel

private theorem partW575k21h21_71 : entry false policyW575k21h21 21 21 106234 89788 5 854074 212340 283120 = true := by
  decide +kernel

private theorem chainW575k21h21_72 : ChainAt false policyW575k21h21 21 21 89788 212340 283120 :=
  ChainAt.close (by decide +kernel : min 283120 (Maple.exteriorCost 89788) < 212340)

private theorem chainW575k21h21_67 : ChainAt false policyW575k21h21 21 21 132707 212340 283120 :=
  ChainAt.cons partW575k21h21_67 (ChainAt.cons partW575k21h21_68 (ChainAt.cons partW575k21h21_69 (ChainAt.cons partW575k21h21_70 (ChainAt.cons partW575k21h21_71 (chainW575k21h21_72)))))

private theorem chainW575k21h21_53 : ChainAt false policyW575k21h21 21 21 177786 212340 283120 :=
  ChainAt.cons partW575k21h21_53 (ChainAt.cons partW575k21h21_54 (ChainAt.cons partW575k21h21_55 (ChainAt.cons partW575k21h21_56 (ChainAt.cons partW575k21h21_57 (ChainAt.cons partW575k21h21_58 (ChainAt.cons partW575k21h21_59 (ChainAt.cons partW575k21h21_60 (ChainAt.cons partW575k21h21_61 (ChainAt.cons partW575k21h21_62 (ChainAt.cons partW575k21h21_63 (ChainAt.cons partW575k21h21_64 (ChainAt.cons partW575k21h21_65 (ChainAt.cons partW575k21h21_66 (chainW575k21h21_67))))))))))))))

private theorem chainW575k21h21_33 : ChainAt false policyW575k21h21 21 21 182384 141560 283120 :=
  ChainAt.split (mid:=212340) (ChainAt.cons partW575k21h21_34 (ChainAt.cons partW575k21h21_35 (chainW575k21h21_36))) (ChainAt.cons partW575k21h21_51 (ChainAt.cons partW575k21h21_52 (chainW575k21h21_53)))

private theorem chainW575k21h21_5 : ChainAt false policyW575k21h21 21 21 186971 0 283120 :=
  ChainAt.split (mid:=141560) (ChainAt.cons partW575k21h21_6 (ChainAt.cons partW575k21h21_7 (ChainAt.cons partW575k21h21_8 (ChainAt.cons partW575k21h21_9 (ChainAt.cons partW575k21h21_10 (ChainAt.cons partW575k21h21_11 (ChainAt.cons partW575k21h21_12 (chainW575k21h21_13)))))))) (ChainAt.cons partW575k21h21_29 (ChainAt.cons partW575k21h21_30 (ChainAt.cons partW575k21h21_31 (ChainAt.cons partW575k21h21_32 (chainW575k21h21_33)))))

private theorem partW575k21h21_74 : entry false policyW575k21h21 21 21 202963 195421 5 1711275 283120 424680 = true := by
  decide +kernel

private theorem partW575k21h21_75 : entry false policyW575k21h21 21 21 195421 193458 5 1657135 283120 424680 = true := by
  decide +kernel

private theorem partW575k21h21_76 : entry false policyW575k21h21 21 21 193458 192861 5 1642597 283120 424680 = true := by
  decide +kernel

private theorem partW575k21h21_78 : entry false policyW575k21h21 21 21 192861 187164 5 1638135 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_79 : entry false policyW575k21h21 21 21 187164 184972 5 1594589 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_80 : entry false policyW575k21h21 21 21 184972 183316 5 1577333 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_81 : entry false policyW575k21h21 21 21 183316 181598 5 1564096 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_82 : entry false policyW575k21h21 21 21 181598 179700 5 1550178 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_83 : entry false policyW575k21h21 21 21 179700 177795 5 1534566 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_84 : entry false policyW575k21h21 21 21 177795 175945 5 1518638 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_85 : entry false policyW575k21h21 21 21 175945 173822 5 1502912 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_86 : entry false policyW575k21h21 21 21 173822 171750 5 1484530 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_87 : entry false policyW575k21h21 21 21 171750 169728 5 1466226 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_88 : entry false policyW575k21h21 21 21 169728 167747 5 1447996 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_89 : entry false policyW575k21h21 21 21 167747 165676 5 1429762 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_90 : entry false policyW575k21h21 21 21 165676 163659 5 1410276 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_91 : entry false policyW575k21h21 21 21 163659 161551 5 1390854 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_92 : entry false policyW575k21h21 21 21 161551 159348 5 1370054 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_93 : entry false policyW575k21h21 21 21 159348 157008 5 1347720 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_94 : entry false policyW575k21h21 21 21 157008 154618 5 1323274 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_95 : entry false policyW575k21h21 21 21 154618 151940 5 1297456 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_96 : entry false policyW575k21h21 21 21 151940 148922 5 1267396 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_97 : entry false policyW575k21h21 21 21 148922 145678 5 1231884 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_98 : entry false policyW575k21h21 21 21 145678 142017 5 1191454 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_99 : entry false policyW575k21h21 21 21 142017 136340 5 1142412 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_100 : entry false policyW575k21h21 21 21 136340 127202 5 1056688 283120 353900 = true := by
  decide +kernel

private theorem partW575k21h21_101 : entry false policyW575k21h21 21 21 127202 110340 5 871246 283120 353900 = true := by
  decide +kernel

private theorem chainW575k21h21_102 : ChainAt false policyW575k21h21 21 21 110340 283120 353900 :=
  ChainAt.close (by decide +kernel : min 353900 (Maple.exteriorCost 110340) < 283120)

private theorem chainW575k21h21_98 : ChainAt false policyW575k21h21 21 21 145678 283120 353900 :=
  ChainAt.cons partW575k21h21_98 (ChainAt.cons partW575k21h21_99 (ChainAt.cons partW575k21h21_100 (ChainAt.cons partW575k21h21_101 (chainW575k21h21_102))))

private theorem chainW575k21h21_84 : ChainAt false policyW575k21h21 21 21 177795 283120 353900 :=
  ChainAt.cons partW575k21h21_84 (ChainAt.cons partW575k21h21_85 (ChainAt.cons partW575k21h21_86 (ChainAt.cons partW575k21h21_87 (ChainAt.cons partW575k21h21_88 (ChainAt.cons partW575k21h21_89 (ChainAt.cons partW575k21h21_90 (ChainAt.cons partW575k21h21_91 (ChainAt.cons partW575k21h21_92 (ChainAt.cons partW575k21h21_93 (ChainAt.cons partW575k21h21_94 (ChainAt.cons partW575k21h21_95 (ChainAt.cons partW575k21h21_96 (ChainAt.cons partW575k21h21_97 (chainW575k21h21_98))))))))))))))

private theorem partW575k21h21_103 : entry false policyW575k21h21 21 21 192861 187917 5 1580539 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_104 : entry false policyW575k21h21 21 21 187917 185255 5 1533779 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_105 : entry false policyW575k21h21 21 21 185255 183787 5 1507465 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_106 : entry false policyW575k21h21 21 21 183787 182337 5 1492574 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_107 : entry false policyW575k21h21 21 21 182337 180895 5 1477584 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_108 : entry false policyW575k21h21 21 21 180895 179514 5 1462378 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_109 : entry false policyW575k21h21 21 21 179514 178093 5 1447520 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_110 : entry false policyW575k21h21 21 21 178093 176685 5 1431914 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_111 : entry false policyW575k21h21 21 21 176685 175244 5 1416110 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_112 : entry false policyW575k21h21 21 21 175244 173546 5 1399558 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_113 : entry false policyW575k21h21 21 21 173546 171837 5 1379530 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_114 : entry false policyW575k21h21 21 21 171837 169987 5 1358746 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_115 : entry false policyW575k21h21 21 21 169987 168046 5 1335468 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_116 : entry false policyW575k21h21 21 21 168046 165797 5 1310074 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_117 : entry false policyW575k21h21 21 21 165797 162844 5 1279230 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_118 : entry false policyW575k21h21 21 21 162844 158347 5 1235986 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_119 : entry false policyW575k21h21 21 21 158347 151055 5 1162236 353900 424680 = true := by
  decide +kernel

private theorem partW575k21h21_120 : entry false policyW575k21h21 21 21 151055 137602 5 1005694 353900 424680 = true := by
  decide +kernel

private theorem chainW575k21h21_121 : ChainAt false policyW575k21h21 21 21 137602 353900 424680 :=
  ChainAt.close (by decide +kernel : min 424680 (Maple.exteriorCost 137602) < 353900)

private theorem chainW575k21h21_109 : ChainAt false policyW575k21h21 21 21 179514 353900 424680 :=
  ChainAt.cons partW575k21h21_109 (ChainAt.cons partW575k21h21_110 (ChainAt.cons partW575k21h21_111 (ChainAt.cons partW575k21h21_112 (ChainAt.cons partW575k21h21_113 (ChainAt.cons partW575k21h21_114 (ChainAt.cons partW575k21h21_115 (ChainAt.cons partW575k21h21_116 (ChainAt.cons partW575k21h21_117 (ChainAt.cons partW575k21h21_118 (ChainAt.cons partW575k21h21_119 (ChainAt.cons partW575k21h21_120 (chainW575k21h21_121))))))))))))

private theorem chainW575k21h21_77 : ChainAt false policyW575k21h21 21 21 192861 283120 424680 :=
  ChainAt.split (mid:=353900) (ChainAt.cons partW575k21h21_78 (ChainAt.cons partW575k21h21_79 (ChainAt.cons partW575k21h21_80 (ChainAt.cons partW575k21h21_81 (ChainAt.cons partW575k21h21_82 (ChainAt.cons partW575k21h21_83 (chainW575k21h21_84))))))) (ChainAt.cons partW575k21h21_103 (ChainAt.cons partW575k21h21_104 (ChainAt.cons partW575k21h21_105 (ChainAt.cons partW575k21h21_106 (ChainAt.cons partW575k21h21_107 (ChainAt.cons partW575k21h21_108 (chainW575k21h21_109)))))))

private theorem partW575k21h21_122 : entry false policyW575k21h21 21 21 202963 197902 5 1608769 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_123 : entry false policyW575k21h21 21 21 197902 193901 5 1553161 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_124 : entry false policyW575k21h21 21 21 193901 190569 5 1505857 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_125 : entry false policyW575k21h21 21 21 190569 187664 5 1463671 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_126 : entry false policyW575k21h21 21 21 187664 185061 5 1424359 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_127 : entry false policyW575k21h21 21 21 185061 182615 5 1386677 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_128 : entry false policyW575k21h21 21 21 182615 179056 5 1348666 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_129 : entry false policyW575k21h21 21 21 179056 173523 5 1287460 424680 1000000 = true := by
  decide +kernel

private theorem partW575k21h21_130 : entry false policyW575k21h21 21 21 173523 163799 5 1169636 424680 1000000 = true := by
  decide +kernel

private theorem chainW575k21h21_131 : ChainAt false policyW575k21h21 21 21 163799 424680 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163799) < 424680)

private theorem chainW575k21h21_73 : ChainAt false policyW575k21h21 21 21 202963 283120 1000000 :=
  ChainAt.split (mid:=424680) (ChainAt.cons partW575k21h21_74 (ChainAt.cons partW575k21h21_75 (ChainAt.cons partW575k21h21_76 (chainW575k21h21_77)))) (ChainAt.cons partW575k21h21_122 (ChainAt.cons partW575k21h21_123 (ChainAt.cons partW575k21h21_124 (ChainAt.cons partW575k21h21_125 (ChainAt.cons partW575k21h21_126 (ChainAt.cons partW575k21h21_127 (ChainAt.cons partW575k21h21_128 (ChainAt.cons partW575k21h21_129 (ChainAt.cons partW575k21h21_130 (chainW575k21h21_131))))))))))

private theorem chainW575k21h21_1 : ChainAt false policyW575k21h21 21 21 202963 0 1000000 :=
  ChainAt.split (mid:=283120) (ChainAt.cons partW575k21h21_2 (ChainAt.cons partW575k21h21_3 (ChainAt.cons partW575k21h21_4 (chainW575k21h21_5)))) (chainW575k21h21_73)

private theorem coverW575k21h21 : Covers false policyW575k21h21 21 21 :=
  ChainAt.cons partW575k21h21_0 (chainW575k21h21_1)

theorem rangeW575k21h21 : Section false 575 631 21 21 :=
  section_of (p:=12430) (u:=100193) (P:=41024) coverW575k21h21 tollW575k21h21 gainW575k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
