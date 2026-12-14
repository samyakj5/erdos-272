module

public import Conjectures.Erdos272.BayMiniTree

/-! A short witness of size 9 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Bay
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini9_0 : entry 9 9 21 254000 178272 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini9_1 : entry 9 9 21 178272 134285 1 2 846946 0 1000000 = true := by
  decide +kernel

private theorem partMini9_2 : entry 9 9 21 134285 114937 1 2 735399 0 1000000 = true := by
  decide +kernel

private theorem partMini9_3 : entry 9 9 21 114937 100128 1 3 680548 0 1000000 = true := by
  decide +kernel

private theorem partMini9_4 : entry 9 9 21 100128 92571 1 3 635361 0 1000000 = true := by
  decide +kernel

private theorem partMini9_5 : entry 9 9 21 92571 89300 1 3 611010 0 1000000 = true := by
  decide +kernel

private theorem partMini9_7 : entry 9 9 21 89300 82329 1 4 600163 0 99126 = true := by
  decide +kernel

private theorem partMini9_8 : entry 9 9 21 82329 79409 1 4 576361 0 99126 = true := by
  decide +kernel

private theorem partMini9_10 : entry 9 9 21 79409 72840 2 4 566093 0 49563 = true := by
  decide +kernel

private theorem partMini9_11 : entry 9 9 21 72840 66662 2 4 542278 0 49563 = true := by
  decide +kernel

private theorem partMini9_12 : entry 9 9 21 66662 61389 2 4 518880 0 49563 = true := by
  decide +kernel

private theorem partMini9_13 : entry 9 9 21 61389 57263 2 4 498037 0 49563 = true := by
  decide +kernel

private theorem partMini9_14 : entry 9 9 21 57263 53771 2 4 481094 0 49563 = true := by
  decide +kernel

private theorem partMini9_15 : entry 9 9 21 53771 51070 2 5 466272 0 49563 = true := by
  decide +kernel

private theorem partMini9_16 : entry 9 9 21 51070 49020 2 5 454474 0 49563 = true := by
  decide +kernel

private theorem partMini9_18 : entry 9 9 21 49020 43022 2 5 445310 0 24781 = true := by
  decide +kernel

private theorem partMini9_19 : entry 9 9 21 43022 38331 2 5 417335 0 24781 = true := by
  decide +kernel

private theorem partMini9_20 : entry 9 9 21 38331 34875 2 5 394067 0 24781 = true := by
  decide +kernel

private theorem partMini9_21 : entry 9 9 21 34875 32296 2 5 375997 0 24781 = true := by
  decide +kernel

private theorem partMini9_23 : entry 9 9 21 32296 27627 3 5 361922 0 12390 = true := by
  decide +kernel

private theorem partMini9_24 : entry 9 9 21 27627 22127 3 5 334928 0 12390 = true := by
  decide +kernel

private theorem partMini9_25 : entry 9 9 21 22127 15880 3 5 300003 0 12390 = true := by
  decide +kernel

private theorem partMini9_26 : entry 9 9 21 15880 9582 3 5 254532 0 12390 = true := by
  decide +kernel

private theorem partMini9_27 : entry 9 9 21 9582 3300 3 5 198276 0 12390 = true := by
  decide +kernel

private theorem partMini9_28 : entry 9 9 21 3300 0 3 6 117392 0 12390 = true := by
  decide +kernel

private theorem chainMini9_27 : ChainAt 9 9 21 9582 0 12390 :=
  ChainAt.cons partMini9_27 (ChainAt.endAt partMini9_28)

private theorem partMini9_29 : entry 9 9 21 32296 28890 3 5 338244 12390 24781 = true := by
  decide +kernel

private theorem partMini9_30 : entry 9 9 21 28890 24939 3 5 316442 12390 24781 = true := by
  decide +kernel

private theorem partMini9_31 : entry 9 9 21 24939 20504 3 5 288988 12390 24781 = true := by
  decide +kernel

private theorem partMini9_32 : entry 9 9 21 20504 15945 3 5 254452 12390 24781 = true := by
  decide +kernel

private theorem partMini9_33 : entry 9 9 21 15945 11149 3 5 212763 12390 24781 = true := by
  decide +kernel

private theorem partMini9_34 : entry 9 9 21 11149 5414 3 5 156204 12390 24781 = true := by
  decide +kernel

private theorem chainMini9_35 : ChainAt 9 9 21 5414 12390 24781 :=
  ChainAt.close (by decide +kernel : min 24781 (Maple.exteriorCost 5414) < 12390)

private theorem chainMini9_33 : ChainAt 9 9 21 15945 12390 24781 :=
  ChainAt.cons partMini9_33 (ChainAt.cons partMini9_34 (chainMini9_35))

private theorem chainMini9_22 : ChainAt 9 9 21 32296 0 24781 :=
  ChainAt.split (mid:=12390) (ChainAt.cons partMini9_23 (ChainAt.cons partMini9_24 (ChainAt.cons partMini9_25 (ChainAt.cons partMini9_26 (chainMini9_27))))) (ChainAt.cons partMini9_29 (ChainAt.cons partMini9_30 (ChainAt.cons partMini9_31 (ChainAt.cons partMini9_32 (chainMini9_33)))))

private theorem partMini9_36 : entry 9 9 21 49020 45332 2 5 410860 24781 49563 = true := by
  decide +kernel

private theorem partMini9_37 : entry 9 9 21 45332 42529 2 5 391122 24781 49563 = true := by
  decide +kernel

private theorem partMini9_38 : entry 9 9 21 42529 40411 2 5 375374 24781 49563 = true := by
  decide +kernel

private theorem partMini9_40 : entry 9 9 21 40411 36486 2 5 362984 24781 37172 = true := by
  decide +kernel

private theorem partMini9_41 : entry 9 9 21 36486 33730 2 5 338723 24781 37172 = true := by
  decide +kernel

private theorem partMini9_42 : entry 9 9 21 33730 31728 3 5 320491 24781 37172 = true := by
  decide +kernel

private theorem partMini9_43 : entry 9 9 21 31728 29184 3 5 306502 24781 37172 = true := by
  decide +kernel

private theorem partMini9_44 : entry 9 9 21 29184 26472 3 5 287643 24781 37172 = true := by
  decide +kernel

private theorem partMini9_45 : entry 9 9 21 26472 23436 3 5 265903 24781 37172 = true := by
  decide +kernel

private theorem partMini9_46 : entry 9 9 21 23436 20252 3 5 238932 24781 37172 = true := by
  decide +kernel

private theorem partMini9_47 : entry 9 9 21 20252 16744 3 5 206335 24781 37172 = true := by
  decide +kernel

private theorem partMini9_48 : entry 9 9 21 16744 11827 3 5 161550 24781 37172 = true := by
  decide +kernel

private theorem chainMini9_49 : ChainAt 9 9 21 11827 24781 37172 :=
  ChainAt.close (by decide +kernel : min 37172 (Maple.exteriorCost 11827) < 24781)

private theorem chainMini9_45 : ChainAt 9 9 21 26472 24781 37172 :=
  ChainAt.cons partMini9_45 (ChainAt.cons partMini9_46 (ChainAt.cons partMini9_47 (ChainAt.cons partMini9_48 (chainMini9_49))))

private theorem partMini9_50 : entry 9 9 21 40411 36867 2 5 337467 37172 49563 = true := by
  decide +kernel

private theorem partMini9_51 : entry 9 9 21 36867 34278 2 5 312630 37172 49563 = true := by
  decide +kernel

private theorem partMini9_52 : entry 9 9 21 34278 32244 3 5 292951 37172 49563 = true := by
  decide +kernel

private theorem partMini9_53 : entry 9 9 21 32244 29902 3 5 276345 37172 49563 = true := by
  decide +kernel

private theorem partMini9_54 : entry 9 9 21 29902 27326 3 5 255649 37172 49563 = true := by
  decide +kernel

private theorem partMini9_55 : entry 9 9 21 27326 24302 3 5 230308 37172 49563 = true := by
  decide +kernel

private theorem partMini9_56 : entry 9 9 21 24302 20767 3 5 195383 37172 49563 = true := by
  decide +kernel

private theorem partMini9_57 : entry 9 9 21 20767 14359 3 5 140200 37172 49563 = true := by
  decide +kernel

private theorem chainMini9_58 : ChainAt 9 9 21 14359 37172 49563 :=
  ChainAt.close (by decide +kernel : min 49563 (Maple.exteriorCost 14359) < 37172)

private theorem chainMini9_55 : ChainAt 9 9 21 27326 37172 49563 :=
  ChainAt.cons partMini9_55 (ChainAt.cons partMini9_56 (ChainAt.cons partMini9_57 (chainMini9_58)))

private theorem chainMini9_39 : ChainAt 9 9 21 40411 24781 49563 :=
  ChainAt.split (mid:=37172) (ChainAt.cons partMini9_40 (ChainAt.cons partMini9_41 (ChainAt.cons partMini9_42 (ChainAt.cons partMini9_43 (ChainAt.cons partMini9_44 (chainMini9_45)))))) (ChainAt.cons partMini9_50 (ChainAt.cons partMini9_51 (ChainAt.cons partMini9_52 (ChainAt.cons partMini9_53 (ChainAt.cons partMini9_54 (chainMini9_55))))))

private theorem chainMini9_17 : ChainAt 9 9 21 49020 0 49563 :=
  ChainAt.split (mid:=24781) (ChainAt.cons partMini9_18 (ChainAt.cons partMini9_19 (ChainAt.cons partMini9_20 (ChainAt.cons partMini9_21 (chainMini9_22))))) (ChainAt.cons partMini9_36 (ChainAt.cons partMini9_37 (ChainAt.cons partMini9_38 (chainMini9_39))))

private theorem chainMini9_13 : ChainAt 9 9 21 61389 0 49563 :=
  ChainAt.cons partMini9_13 (ChainAt.cons partMini9_14 (ChainAt.cons partMini9_15 (ChainAt.cons partMini9_16 (chainMini9_17))))

private theorem partMini9_59 : entry 9 9 21 79409 74839 1 4 522134 49563 99126 = true := by
  decide +kernel

private theorem partMini9_60 : entry 9 9 21 74839 71757 2 4 502271 49563 99126 = true := by
  decide +kernel

private theorem partMini9_61 : entry 9 9 21 71757 68895 2 4 488364 49563 99126 = true := by
  decide +kernel

private theorem partMini9_62 : entry 9 9 21 68895 66607 2 4 475042 49563 99126 = true := by
  decide +kernel

private theorem partMini9_64 : entry 9 9 21 66607 60271 2 4 464081 49563 74344 = true := by
  decide +kernel

private theorem partMini9_65 : entry 9 9 21 60271 55109 2 5 432083 49563 74344 = true := by
  decide +kernel

private theorem partMini9_66 : entry 9 9 21 55109 50840 2 5 403868 49563 74344 = true := by
  decide +kernel

private theorem partMini9_67 : entry 9 9 21 50840 47514 2 5 378699 49563 74344 = true := by
  decide +kernel

private theorem partMini9_68 : entry 9 9 21 47514 44932 2 5 357656 49563 74344 = true := by
  decide +kernel

private theorem partMini9_69 : entry 9 9 21 44932 43039 2 5 340262 49563 74344 = true := by
  decide +kernel

private theorem partMini9_71 : entry 9 9 21 43039 39139 2 5 326812 49563 61953 = true := by
  decide +kernel

private theorem partMini9_72 : entry 9 9 21 39139 36156 2 5 296781 49563 61953 = true := by
  decide +kernel

private theorem partMini9_73 : entry 9 9 21 36156 33876 2 5 271049 49563 61953 = true := by
  decide +kernel

private theorem partMini9_74 : entry 9 9 21 33876 31649 3 5 249128 49563 61953 = true := by
  decide +kernel

private theorem partMini9_75 : entry 9 9 21 31649 28846 3 5 225056 49563 61953 = true := by
  decide +kernel

private theorem partMini9_76 : entry 9 9 21 28846 24679 3 5 188864 49563 61953 = true := by
  decide +kernel

private theorem partMini9_77 : entry 9 9 21 24679 16343 3 6 97302 49563 61953 = true := by
  decide +kernel

private theorem chainMini9_78 : ChainAt 9 9 21 16343 49563 61953 :=
  ChainAt.close (by decide +kernel : min 61953 (Maple.exteriorCost 16343) < 49563)

private theorem chainMini9_76 : ChainAt 9 9 21 28846 49563 61953 :=
  ChainAt.cons partMini9_76 (ChainAt.cons partMini9_77 (chainMini9_78))

private theorem partMini9_79 : entry 9 9 21 43039 40131 2 5 292682 61953 74344 = true := by
  decide +kernel

private theorem partMini9_80 : entry 9 9 21 40131 37722 2 5 265591 61953 74344 = true := by
  decide +kernel

private theorem partMini9_81 : entry 9 9 21 37722 35732 2 5 240010 61953 74344 = true := by
  decide +kernel

private theorem partMini9_82 : entry 9 9 21 35732 33821 2 5 215649 61953 74344 = true := by
  decide +kernel

private theorem partMini9_83 : entry 9 9 21 33821 30262 3 5 187807 61953 74344 = true := by
  decide +kernel

private theorem partMini9_84 : entry 9 9 21 30262 22384 3 6 95761 61953 74344 = true := by
  decide +kernel

private theorem chainMini9_85 : ChainAt 9 9 21 22384 61953 74344 :=
  ChainAt.close (by decide +kernel : min 74344 (Maple.exteriorCost 22384) < 61953)

private theorem chainMini9_84 : ChainAt 9 9 21 30262 61953 74344 :=
  ChainAt.cons partMini9_84 (chainMini9_85)

private theorem chainMini9_70 : ChainAt 9 9 21 43039 49563 74344 :=
  ChainAt.split (mid:=61953) (ChainAt.cons partMini9_71 (ChainAt.cons partMini9_72 (ChainAt.cons partMini9_73 (ChainAt.cons partMini9_74 (ChainAt.cons partMini9_75 (chainMini9_76)))))) (ChainAt.cons partMini9_79 (ChainAt.cons partMini9_80 (ChainAt.cons partMini9_81 (ChainAt.cons partMini9_82 (ChainAt.cons partMini9_83 (chainMini9_84))))))

private theorem partMini9_86 : entry 9 9 21 66607 61672 2 5 427939 74344 99126 = true := by
  decide +kernel

private theorem partMini9_87 : entry 9 9 21 61672 57533 2 5 398601 74344 99126 = true := by
  decide +kernel

private theorem partMini9_88 : entry 9 9 21 57533 54048 2 5 371753 74344 99126 = true := by
  decide +kernel

private theorem partMini9_89 : entry 9 9 21 54048 51262 2 5 347087 74344 99126 = true := by
  decide +kernel

private theorem partMini9_90 : entry 9 9 21 51262 49053 2 5 325616 74344 99126 = true := by
  decide +kernel

private theorem partMini9_92 : entry 9 9 21 49053 44887 2 5 307173 74344 86735 = true := by
  decide +kernel

private theorem partMini9_93 : entry 9 9 21 44887 41421 2 5 267598 74344 86735 = true := by
  decide +kernel

private theorem partMini9_94 : entry 9 9 21 41421 38202 2 5 226921 74344 86735 = true := by
  decide +kernel

private theorem partMini9_95 : entry 9 9 21 38202 33461 2 5 175064 74344 86735 = true := by
  decide +kernel

private theorem chainMini9_96 : ChainAt 9 9 21 33461 74344 86735 :=
  ChainAt.close (by decide +kernel : min 86735 (Maple.exteriorCost 33461) < 74344)

private theorem partMini9_97 : entry 9 9 21 49053 44497 2 5 263204 86735 99126 = true := by
  decide +kernel

private theorem partMini9_98 : entry 9 9 21 44497 39317 2 5 198967 86735 99126 = true := by
  decide +kernel

private theorem chainMini9_99 : ChainAt 9 9 21 39317 86735 99126 :=
  ChainAt.close (by decide +kernel : min 99126 (Maple.exteriorCost 39317) < 86735)

private theorem chainMini9_91 : ChainAt 9 9 21 49053 74344 99126 :=
  ChainAt.split (mid:=86735) (ChainAt.cons partMini9_92 (ChainAt.cons partMini9_93 (ChainAt.cons partMini9_94 (ChainAt.cons partMini9_95 (chainMini9_96))))) (ChainAt.cons partMini9_97 (ChainAt.cons partMini9_98 (chainMini9_99)))

private theorem chainMini9_63 : ChainAt 9 9 21 66607 49563 99126 :=
  ChainAt.split (mid:=74344) (ChainAt.cons partMini9_64 (ChainAt.cons partMini9_65 (ChainAt.cons partMini9_66 (ChainAt.cons partMini9_67 (ChainAt.cons partMini9_68 (ChainAt.cons partMini9_69 (chainMini9_70))))))) (ChainAt.cons partMini9_86 (ChainAt.cons partMini9_87 (ChainAt.cons partMini9_88 (ChainAt.cons partMini9_89 (ChainAt.cons partMini9_90 (chainMini9_91))))))

private theorem chainMini9_62 : ChainAt 9 9 21 68895 49563 99126 :=
  ChainAt.cons partMini9_62 (chainMini9_63)

private theorem chainMini9_9 : ChainAt 9 9 21 79409 0 99126 :=
  ChainAt.split (mid:=49563) (ChainAt.cons partMini9_10 (ChainAt.cons partMini9_11 (ChainAt.cons partMini9_12 (chainMini9_13)))) (ChainAt.cons partMini9_59 (ChainAt.cons partMini9_60 (ChainAt.cons partMini9_61 (chainMini9_62))))

private theorem partMini9_100 : entry 9 9 21 89300 80641 1 4 512448 99126 1000000 = true := by
  decide +kernel

private theorem partMini9_101 : entry 9 9 21 80641 75554 1 4 467875 99126 1000000 = true := by
  decide +kernel

private theorem partMini9_102 : entry 9 9 21 75554 72910 1 4 438954 99126 1000000 = true := by
  decide +kernel

private theorem partMini9_104 : entry 9 9 21 72910 69029 2 4 422896 99126 128743 = true := by
  decide +kernel

private theorem partMini9_105 : entry 9 9 21 69029 66029 2 4 397751 99126 128743 = true := by
  decide +kernel

private theorem partMini9_106 : entry 9 9 21 66029 63560 2 5 376745 99126 128743 = true := by
  decide +kernel

private theorem partMini9_107 : entry 9 9 21 63560 61464 2 5 358169 99126 128743 = true := by
  decide +kernel

private theorem partMini9_109 : entry 9 9 21 61464 56793 2 5 341272 99126 113934 = true := by
  decide +kernel

private theorem partMini9_110 : entry 9 9 21 56793 52706 2 5 298466 99126 113934 = true := by
  decide +kernel

private theorem partMini9_111 : entry 9 9 21 52706 48330 2 5 251286 99126 113934 = true := by
  decide +kernel

private theorem partMini9_112 : entry 9 9 21 48330 41732 2 5 171583 99126 113934 = true := by
  decide +kernel

private theorem chainMini9_113 : ChainAt 9 9 21 41732 99126 113934 :=
  ChainAt.close (by decide +kernel : min 113934 (Maple.exteriorCost 41732) < 99126)

private theorem partMini9_114 : entry 9 9 21 61464 55851 2 5 292414 113934 128743 = true := by
  decide +kernel

private theorem partMini9_115 : entry 9 9 21 55851 48002 2 5 208722 113934 128743 = true := by
  decide +kernel

private theorem chainMini9_116 : ChainAt 9 9 21 48002 113934 128743 :=
  ChainAt.close (by decide +kernel : min 128743 (Maple.exteriorCost 48002) < 113934)

private theorem chainMini9_108 : ChainAt 9 9 21 61464 99126 128743 :=
  ChainAt.split (mid:=113934) (ChainAt.cons partMini9_109 (ChainAt.cons partMini9_110 (ChainAt.cons partMini9_111 (ChainAt.cons partMini9_112 (chainMini9_113))))) (ChainAt.cons partMini9_114 (ChainAt.cons partMini9_115 (chainMini9_116)))

private theorem chainMini9_106 : ChainAt 9 9 21 66029 99126 128743 :=
  ChainAt.cons partMini9_106 (ChainAt.cons partMini9_107 (chainMini9_108))

private theorem partMini9_117 : entry 9 9 21 72910 67048 1 5 356474 128743 1000000 = true := by
  decide +kernel

private theorem partMini9_118 : entry 9 9 21 67048 61039 2 5 296412 128743 1000000 = true := by
  decide +kernel

private theorem partMini9_119 : entry 9 9 21 61039 51355 2 5 188206 128743 1000000 = true := by
  decide +kernel

private theorem chainMini9_120 : ChainAt 9 9 21 51355 128743 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 51355) < 128743)

private theorem chainMini9_119 : ChainAt 9 9 21 61039 128743 1000000 :=
  ChainAt.cons partMini9_119 (chainMini9_120)

private theorem chainMini9_103 : ChainAt 9 9 21 72910 99126 1000000 :=
  ChainAt.split (mid:=128743) (ChainAt.cons partMini9_104 (ChainAt.cons partMini9_105 (chainMini9_106))) (ChainAt.cons partMini9_117 (ChainAt.cons partMini9_118 (chainMini9_119)))

private theorem chainMini9_6 : ChainAt 9 9 21 89300 0 1000000 :=
  ChainAt.split (mid:=99126) (ChainAt.cons partMini9_7 (ChainAt.cons partMini9_8 (chainMini9_9))) (ChainAt.cons partMini9_100 (ChainAt.cons partMini9_101 (ChainAt.cons partMini9_102 (chainMini9_103))))

theorem coverMini9 : Covers 9 9 21 :=
  ChainAt.cons partMini9_0 (ChainAt.cons partMini9_1 (ChainAt.cons partMini9_2 (ChainAt.cons partMini9_3 (ChainAt.cons partMini9_4 (ChainAt.cons partMini9_5 (chainMini9_6))))))

end Conjectures.Erdos272.ShortBound.Bay
