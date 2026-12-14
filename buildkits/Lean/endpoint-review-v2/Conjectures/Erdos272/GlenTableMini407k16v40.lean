module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 16 and 16 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k16v40_0 : entry 407 449 44 14849 99653 16 16 40 254000 217855 1 7 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_1 : entry 407 449 44 14849 99653 16 16 40 217855 198810 1 6 935999 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_2 : entry 407 449 44 14849 99653 16 16 40 198810 186732 1 7 894263 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_3 : entry 407 449 44 14849 99653 16 16 40 186732 182337 1 7 866750 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_4 : entry 407 449 44 14849 99653 16 16 40 182337 177887 1 7 856519 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_5 : entry 407 449 44 14849 99653 16 16 40 177887 175473 1 7 846034 0 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_7 : entry 407 449 44 14849 99653 16 16 40 175473 168115 1 7 840290 0 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_8 : entry 407 449 44 14849 99653 16 16 40 168115 164194 2 7 822537 0 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_9 : entry 407 449 44 14849 99653 16 16 40 164194 161559 2 7 812918 0 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_11 : entry 407 449 44 14849 99653 16 16 40 161559 141467 2 7 806389 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_12 : entry 407 449 44 14849 99653 16 16 40 141467 124984 2 8 754742 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_13 : entry 407 449 44 14849 99653 16 16 40 124984 114221 2 8 709562 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_14 : entry 407 449 44 14849 99653 16 16 40 114221 100926 3 8 678432 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_15 : entry 407 449 44 14849 99653 16 16 40 100926 92037 3 8 637878 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_16 : entry 407 449 44 14849 99653 16 16 40 92037 87307 3 8 609253 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_17 : entry 407 449 44 14849 99653 16 16 40 87307 85037 3 8 593456 0 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_19 : entry 407 449 44 14849 99653 16 16 40 85037 72324 4 8 585723 0 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_20 : entry 407 449 44 14849 99653 16 16 40 72324 65725 4 8 540363 0 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_21 : entry 407 449 44 14849 99653 16 16 40 65725 62698 4 8 515238 0 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_23 : entry 407 449 44 14849 99653 16 16 40 62698 53474 4 8 503292 0 28375 = true := by
  decide +kernel

private theorem partMini407k16v40_24 : entry 407 449 44 14849 99653 16 16 40 53474 46537 4 386810 464989 0 28375 = true := by
  decide +kernel

private theorem partMini407k16v40_25 : entry 407 449 44 14849 99653 16 16 40 46537 36598 4 401583 433949 0 28375 = true := by
  decide +kernel

private theorem partMini407k16v40_26 : entry 407 449 44 14849 99653 16 16 40 36598 22279 4 423167 385113 0 28375 = true := by
  decide +kernel

private theorem partMini407k16v40_27 : entry 407 449 44 14849 99653 16 16 40 22279 0 4 9 301024 0 28375 = true := by
  decide +kernel

private theorem partMini407k16v40_28 : entry 407 449 44 14849 99653 16 16 40 62698 60001 4 8 472290 28375 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_30 : entry 407 449 44 14849 99653 16 16 40 60001 54514 4 8 459897 28375 42563 = true := by
  decide +kernel

private theorem partMini407k16v40_31 : entry 407 449 44 14849 99653 16 16 40 54514 47699 4 330541 433506 28375 42563 = true := by
  decide +kernel

private theorem partMini407k16v40_32 : entry 407 449 44 14849 99653 16 16 40 47699 37751 4 344771 398096 28375 42563 = true := by
  decide +kernel

private theorem partMini407k16v40_33 : entry 407 449 44 14849 99653 16 16 40 37751 22952 4 365933 339192 28375 42563 = true := by
  decide +kernel

private theorem partMini407k16v40_34 : entry 407 449 44 14849 99653 16 16 40 22952 0 4 9 220251 28375 42563 = true := by
  decide +kernel

private theorem chainMini407k16v40_32 : ChainAt 407 449 44 14849 99653 16 16 40 47699 28375 42563 :=
  ChainAt.cons partMini407k16v40_32 (ChainAt.cons partMini407k16v40_33 (ChainAt.endAt partMini407k16v40_34))

private theorem partMini407k16v40_35 : entry 407 449 44 14849 99653 16 16 40 60001 56864 4 292561 440904 42563 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_36 : entry 407 449 44 14849 99653 16 16 40 56864 52292 4 298957 424723 42563 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_37 : entry 407 449 44 14849 99653 16 16 40 52292 45616 4 308356 399822 42563 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_38 : entry 407 449 44 14849 99653 16 16 40 45616 35755 4 322245 359944 42563 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_39 : entry 407 449 44 14849 99653 16 16 40 35755 21144 4 343140 289411 42563 56751 = true := by
  decide +kernel

private theorem partMini407k16v40_40 : entry 407 449 44 14849 99653 16 16 40 21144 0 4 374988 80583 42563 56751 = true := by
  decide +kernel

private theorem chainMini407k16v40_37 : ChainAt 407 449 44 14849 99653 16 16 40 52292 42563 56751 :=
  ChainAt.cons partMini407k16v40_37 (ChainAt.cons partMini407k16v40_38 (ChainAt.cons partMini407k16v40_39 (ChainAt.endAt partMini407k16v40_40)))

private theorem chainMini407k16v40_29 : ChainAt 407 449 44 14849 99653 16 16 40 60001 28375 56751 :=
  ChainAt.split (mid:=42563) (ChainAt.cons partMini407k16v40_30 (ChainAt.cons partMini407k16v40_31 (chainMini407k16v40_32))) (ChainAt.cons partMini407k16v40_35 (ChainAt.cons partMini407k16v40_36 (chainMini407k16v40_37)))

private theorem chainMini407k16v40_22 : ChainAt 407 449 44 14849 99653 16 16 40 62698 0 56751 :=
  ChainAt.split (mid:=28375) (ChainAt.cons partMini407k16v40_23 (ChainAt.cons partMini407k16v40_24 (ChainAt.cons partMini407k16v40_25 (ChainAt.cons partMini407k16v40_26 (ChainAt.endAt partMini407k16v40_27))))) (ChainAt.cons partMini407k16v40_28 (chainMini407k16v40_29))

private theorem partMini407k16v40_41 : entry 407 449 44 14849 99653 16 16 40 85037 79570 4 8 538696 56751 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_42 : entry 407 449 44 14849 99653 16 16 40 79570 76317 4 8 515320 56751 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_43 : entry 407 449 44 14849 99653 16 16 40 76317 74280 4 8 500824 56751 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_45 : entry 407 449 44 14849 99653 16 16 40 74280 69108 4 8 491500 56751 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_46 : entry 407 449 44 14849 99653 16 16 40 69108 66235 4 8 466867 56751 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_48 : entry 407 449 44 14849 99653 16 16 40 66235 62726 4 8 452518 56751 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_49 : entry 407 449 44 14849 99653 16 16 40 62726 60840 4 8 434248 56751 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_51 : entry 407 449 44 14849 99653 16 16 40 60840 57215 4 264370 424051 56751 63844 = true := by
  decide +kernel

private theorem partMini407k16v40_52 : entry 407 449 44 14849 99653 16 16 40 57215 51918 4 271696 403604 56751 63844 = true := by
  decide +kernel

private theorem partMini407k16v40_53 : entry 407 449 44 14849 99653 16 16 40 51918 44141 4 282500 371326 56751 63844 = true := by
  decide +kernel

private theorem partMini407k16v40_54 : entry 407 449 44 14849 99653 16 16 40 44141 32476 4 298582 316706 56751 63844 = true := by
  decide +kernel

private theorem partMini407k16v40_55 : entry 407 449 44 14849 99653 16 16 40 32476 14082 4 323224 199332 56751 63844 = true := by
  decide +kernel

private theorem chainMini407k16v40_56 : ChainAt 407 449 44 14849 99653 16 16 40 14082 56751 63844 :=
  ChainAt.close (by decide +kernel : min 63844 (Maple.exteriorCost 14082) < 56751)

private theorem partMini407k16v40_57 : entry 407 449 44 14849 99653 16 16 40 60840 57685 4 251192 412391 63844 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_58 : entry 407 449 44 14849 99653 16 16 40 57685 53141 4 257541 393649 63844 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_59 : entry 407 449 44 14849 99653 16 16 40 53141 46423 4 266757 364593 63844 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_60 : entry 407 449 44 14849 99653 16 16 40 46423 36212 4 280544 315503 63844 70938 = true := by
  decide +kernel

private theorem partMini407k16v40_61 : entry 407 449 44 14849 99653 16 16 40 36212 20278 4 301884 212070 63844 70938 = true := by
  decide +kernel

private theorem chainMini407k16v40_62 : ChainAt 407 449 44 14849 99653 16 16 40 20278 63844 70938 :=
  ChainAt.close (by decide +kernel : min 70938 (Maple.exteriorCost 20278) < 63844)

private theorem chainMini407k16v40_50 : ChainAt 407 449 44 14849 99653 16 16 40 60840 56751 70938 :=
  ChainAt.split (mid:=63844) (ChainAt.cons partMini407k16v40_51 (ChainAt.cons partMini407k16v40_52 (ChainAt.cons partMini407k16v40_53 (ChainAt.cons partMini407k16v40_54 (ChainAt.cons partMini407k16v40_55 (chainMini407k16v40_56)))))) (ChainAt.cons partMini407k16v40_57 (ChainAt.cons partMini407k16v40_58 (ChainAt.cons partMini407k16v40_59 (ChainAt.cons partMini407k16v40_60 (ChainAt.cons partMini407k16v40_61 (chainMini407k16v40_62))))))

private theorem chainMini407k16v40_49 : ChainAt 407 449 44 14849 99653 16 16 40 62726 56751 70938 :=
  ChainAt.cons partMini407k16v40_49 (chainMini407k16v40_50)

private theorem partMini407k16v40_63 : entry 407 449 44 14849 99653 16 16 40 66235 63677 4 8 431344 70938 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_65 : entry 407 449 44 14849 99653 16 16 40 63677 61302 4 8 416752 70938 78032 = true := by
  decide +kernel

private theorem partMini407k16v40_66 : entry 407 449 44 14849 99653 16 16 40 61302 58895 4 237131 402626 70938 78032 = true := by
  decide +kernel

private theorem partMini407k16v40_67 : entry 407 449 44 14849 99653 16 16 40 58895 55333 4 241948 387662 70938 78032 = true := by
  decide +kernel

private theorem partMini407k16v40_68 : entry 407 449 44 14849 99653 16 16 40 55333 50132 4 249121 364107 70938 78032 = true := by
  decide +kernel

private theorem partMini407k16v40_69 : entry 407 449 44 14849 99653 16 16 40 50132 42401 4 259688 325796 70938 78032 = true := by
  decide +kernel

private theorem partMini407k16v40_70 : entry 407 449 44 14849 99653 16 16 40 42401 30592 4 275610 254436 70938 78032 = true := by
  decide +kernel

private theorem chainMini407k16v40_71 : ChainAt 407 449 44 14849 99653 16 16 40 30592 70938 78032 :=
  ChainAt.close (by decide +kernel : min 78032 (Maple.exteriorCost 30592) < 70938)

private theorem partMini407k16v40_72 : entry 407 449 44 14849 99653 16 16 40 63677 61346 5 8 404157 78032 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_74 : entry 407 449 44 14849 99653 16 16 40 61346 58600 4 223949 389416 78032 81579 = true := by
  decide +kernel

private theorem partMini407k16v40_75 : entry 407 449 44 14849 99653 16 16 40 58600 54543 4 229427 371092 78032 81579 = true := by
  decide +kernel

private theorem partMini407k16v40_76 : entry 407 449 44 14849 99653 16 16 40 54543 48495 4 237575 341678 78032 81579 = true := by
  decide +kernel

private theorem partMini407k16v40_77 : entry 407 449 44 14849 99653 16 16 40 48495 39280 4 249848 290306 78032 81579 = true := by
  decide +kernel

private theorem partMini407k16v40_78 : entry 407 449 44 14849 99653 16 16 40 39280 23725 5 238410 165061 78032 81579 = true := by
  decide +kernel

private theorem chainMini407k16v40_79 : ChainAt 407 449 44 14849 99653 16 16 40 23725 78032 81579 :=
  ChainAt.close (by decide +kernel : min 81579 (Maple.exteriorCost 23725) < 78032)

private theorem partMini407k16v40_80 : entry 407 449 44 14849 99653 16 16 40 61346 58790 5 188350 382209 81579 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_81 : entry 407 449 44 14849 99653 16 16 40 58790 55002 5 193295 364538 81579 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_82 : entry 407 449 44 14849 99653 16 16 40 55002 49294 5 200668 336082 81579 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_83 : entry 407 449 44 14849 99653 16 16 40 49294 40489 5 211879 285755 81579 85126 = true := by
  decide +kernel

private theorem partMini407k16v40_84 : entry 407 449 44 14849 99653 16 16 40 40489 24948 5 229420 157925 81579 85126 = true := by
  decide +kernel

private theorem chainMini407k16v40_85 : ChainAt 407 449 44 14849 99653 16 16 40 24948 81579 85126 :=
  ChainAt.close (by decide +kernel : min 85126 (Maple.exteriorCost 24948) < 81579)

private theorem chainMini407k16v40_73 : ChainAt 407 449 44 14849 99653 16 16 40 61346 78032 85126 :=
  ChainAt.split (mid:=81579) (ChainAt.cons partMini407k16v40_74 (ChainAt.cons partMini407k16v40_75 (ChainAt.cons partMini407k16v40_76 (ChainAt.cons partMini407k16v40_77 (ChainAt.cons partMini407k16v40_78 (chainMini407k16v40_79)))))) (ChainAt.cons partMini407k16v40_80 (ChainAt.cons partMini407k16v40_81 (ChainAt.cons partMini407k16v40_82 (ChainAt.cons partMini407k16v40_83 (ChainAt.cons partMini407k16v40_84 (chainMini407k16v40_85))))))

private theorem chainMini407k16v40_64 : ChainAt 407 449 44 14849 99653 16 16 40 63677 70938 85126 :=
  ChainAt.split (mid:=78032) (ChainAt.cons partMini407k16v40_65 (ChainAt.cons partMini407k16v40_66 (ChainAt.cons partMini407k16v40_67 (ChainAt.cons partMini407k16v40_68 (ChainAt.cons partMini407k16v40_69 (ChainAt.cons partMini407k16v40_70 (chainMini407k16v40_71))))))) (ChainAt.cons partMini407k16v40_72 (chainMini407k16v40_73))

private theorem chainMini407k16v40_47 : ChainAt 407 449 44 14849 99653 16 16 40 66235 56751 85126 :=
  ChainAt.split (mid:=70938) (ChainAt.cons partMini407k16v40_48 (chainMini407k16v40_49)) (ChainAt.cons partMini407k16v40_63 (chainMini407k16v40_64))

private theorem partMini407k16v40_86 : entry 407 449 44 14849 99653 16 16 40 74280 69847 4 8 453843 85126 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_87 : entry 407 449 44 14849 99653 16 16 40 69847 67346 4 8 428775 85126 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_89 : entry 407 449 44 14849 99653 16 16 40 67346 63925 4 8 413784 85126 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_90 : entry 407 449 44 14849 99653 16 16 40 63925 62064 4 8 392084 85126 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_92 : entry 407 449 44 14849 99653 16 16 40 62064 59714 5 8 379603 85126 92220 = true := by
  decide +kernel

private theorem partMini407k16v40_93 : entry 407 449 44 14849 99653 16 16 40 59714 57859 5 185029 363036 85126 92220 = true := by
  decide +kernel

private theorem partMini407k16v40_94 : entry 407 449 44 14849 99653 16 16 40 57859 55096 5 188620 349219 85126 92220 = true := by
  decide +kernel

private theorem partMini407k16v40_95 : entry 407 449 44 14849 99653 16 16 40 55096 50932 5 193993 327164 85126 92220 = true := by
  decide +kernel

private theorem partMini407k16v40_96 : entry 407 449 44 14849 99653 16 16 40 50932 44611 5 202143 289425 85126 92220 = true := by
  decide +kernel

private theorem partMini407k16v40_97 : entry 407 449 44 14849 99653 16 16 40 44611 34269 5 214642 211878 85126 92220 = true := by
  decide +kernel

private theorem chainMini407k16v40_98 : ChainAt 407 449 44 14849 99653 16 16 40 34269 85126 92220 :=
  ChainAt.close (by decide +kernel : min 92220 (Maple.exteriorCost 34269) < 85126)

private theorem partMini407k16v40_99 : entry 407 449 44 14849 99653 16 16 40 62064 59196 5 8 363645 92220 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_100 : entry 407 449 44 14849 99653 16 16 40 59196 57265 5 8 341395 92220 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_101 : entry 407 449 44 14849 99653 16 16 40 57265 54589 5 176833 325208 92220 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_102 : entry 407 449 44 14849 99653 16 16 40 54589 50513 5 182024 300683 92220 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_103 : entry 407 449 44 14849 99653 16 16 40 50513 44005 5 189982 256327 92220 99314 = true := by
  decide +kernel

private theorem partMini407k16v40_104 : entry 407 449 44 14849 99653 16 16 40 44005 27905 5 202819 103914 92220 99314 = true := by
  decide +kernel

private theorem chainMini407k16v40_105 : ChainAt 407 449 44 14849 99653 16 16 40 27905 92220 99314 :=
  ChainAt.close (by decide +kernel : min 99314 (Maple.exteriorCost 27905) < 92220)

private theorem chainMini407k16v40_91 : ChainAt 407 449 44 14849 99653 16 16 40 62064 85126 99314 :=
  ChainAt.split (mid:=92220) (ChainAt.cons partMini407k16v40_92 (ChainAt.cons partMini407k16v40_93 (ChainAt.cons partMini407k16v40_94 (ChainAt.cons partMini407k16v40_95 (ChainAt.cons partMini407k16v40_96 (ChainAt.cons partMini407k16v40_97 (chainMini407k16v40_98))))))) (ChainAt.cons partMini407k16v40_99 (ChainAt.cons partMini407k16v40_100 (ChainAt.cons partMini407k16v40_101 (ChainAt.cons partMini407k16v40_102 (ChainAt.cons partMini407k16v40_103 (ChainAt.cons partMini407k16v40_104 (chainMini407k16v40_105)))))))

private theorem chainMini407k16v40_90 : ChainAt 407 449 44 14849 99653 16 16 40 63925 85126 99314 :=
  ChainAt.cons partMini407k16v40_90 (chainMini407k16v40_91)

private theorem partMini407k16v40_106 : entry 407 449 44 14849 99653 16 16 40 67346 63781 4 8 385750 99314 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_107 : entry 407 449 44 14849 99653 16 16 40 63781 61684 5 8 359417 99314 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_109 : entry 407 449 44 14849 99653 16 16 40 61684 59027 5 8 342587 99314 106408 = true := by
  decide +kernel

private theorem partMini407k16v40_110 : entry 407 449 44 14849 99653 16 16 40 59027 56985 5 160539 319400 99314 106408 = true := by
  decide +kernel

private theorem partMini407k16v40_111 : entry 407 449 44 14849 99653 16 16 40 56985 53813 5 164472 299742 99314 106408 = true := by
  decide +kernel

private theorem partMini407k16v40_112 : entry 407 449 44 14849 99653 16 16 40 53813 48703 5 170611 264564 99314 106408 = true := by
  decide +kernel

private theorem partMini407k16v40_113 : entry 407 449 44 14849 99653 16 16 40 48703 38173 5 180579 179579 99314 106408 = true := by
  decide +kernel

private theorem chainMini407k16v40_114 : ChainAt 407 449 44 14849 99653 16 16 40 38173 99314 106408 :=
  ChainAt.close (by decide +kernel : min 106408 (Maple.exteriorCost 38173) < 99314)

private theorem partMini407k16v40_115 : entry 407 449 44 14849 99653 16 16 40 61684 59191 5 8 321612 106408 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_116 : entry 407 449 44 14849 99653 16 16 40 59191 57319 5 8 296713 106408 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_117 : entry 407 449 44 14849 99653 16 16 40 57319 54764 5 150966 275590 106408 113502 = true := by
  decide +kernel

private theorem partMini407k16v40_118 : entry 407 449 44 14849 99653 16 16 40 54764 50345 5 155888 241433 106408 113502 = true := by
  decide +kernel

private theorem chainMini407k16v40_119 : ChainAt 407 449 44 14849 99653 16 16 40 50345 106408 113502 :=
  ChainAt.close (by decide +kernel : min 113502 (Maple.exteriorCost 50345) < 106408)

private theorem chainMini407k16v40_108 : ChainAt 407 449 44 14849 99653 16 16 40 61684 99314 113502 :=
  ChainAt.split (mid:=106408) (ChainAt.cons partMini407k16v40_109 (ChainAt.cons partMini407k16v40_110 (ChainAt.cons partMini407k16v40_111 (ChainAt.cons partMini407k16v40_112 (ChainAt.cons partMini407k16v40_113 (chainMini407k16v40_114)))))) (ChainAt.cons partMini407k16v40_115 (ChainAt.cons partMini407k16v40_116 (ChainAt.cons partMini407k16v40_117 (ChainAt.cons partMini407k16v40_118 (chainMini407k16v40_119)))))

private theorem chainMini407k16v40_107 : ChainAt 407 449 44 14849 99653 16 16 40 63781 99314 113502 :=
  ChainAt.cons partMini407k16v40_107 (chainMini407k16v40_108)

private theorem chainMini407k16v40_88 : ChainAt 407 449 44 14849 99653 16 16 40 67346 85126 113502 :=
  ChainAt.split (mid:=99314) (ChainAt.cons partMini407k16v40_89 (chainMini407k16v40_90)) (ChainAt.cons partMini407k16v40_106 (chainMini407k16v40_107))

private theorem chainMini407k16v40_44 : ChainAt 407 449 44 14849 99653 16 16 40 74280 56751 113502 :=
  ChainAt.split (mid:=85126) (ChainAt.cons partMini407k16v40_45 (ChainAt.cons partMini407k16v40_46 (chainMini407k16v40_47))) (ChainAt.cons partMini407k16v40_86 (ChainAt.cons partMini407k16v40_87 (chainMini407k16v40_88)))

private theorem chainMini407k16v40_18 : ChainAt 407 449 44 14849 99653 16 16 40 85037 0 113502 :=
  ChainAt.split (mid:=56751) (ChainAt.cons partMini407k16v40_19 (ChainAt.cons partMini407k16v40_20 (ChainAt.cons partMini407k16v40_21 (chainMini407k16v40_22)))) (ChainAt.cons partMini407k16v40_41 (ChainAt.cons partMini407k16v40_42 (ChainAt.cons partMini407k16v40_43 (chainMini407k16v40_44))))

private theorem chainMini407k16v40_13 : ChainAt 407 449 44 14849 99653 16 16 40 124984 0 113502 :=
  ChainAt.cons partMini407k16v40_13 (ChainAt.cons partMini407k16v40_14 (ChainAt.cons partMini407k16v40_15 (ChainAt.cons partMini407k16v40_16 (ChainAt.cons partMini407k16v40_17 (chainMini407k16v40_18)))))

private theorem partMini407k16v40_120 : entry 407 449 44 14849 99653 16 16 40 161559 145285 2 7 773357 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_121 : entry 407 449 44 14849 99653 16 16 40 145285 130065 2 8 721823 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_122 : entry 407 449 44 14849 99653 16 16 40 130065 118999 3 8 669301 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_123 : entry 407 449 44 14849 99653 16 16 40 118999 111867 3 8 627739 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_124 : entry 407 449 44 14849 99653 16 16 40 111867 107029 3 8 599062 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_125 : entry 407 449 44 14849 99653 16 16 40 107029 104288 3 8 578598 113502 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_127 : entry 407 449 44 14849 99653 16 16 40 104288 93959 3 8 566592 113502 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_128 : entry 407 449 44 14849 99653 16 16 40 93959 87775 4 8 518140 113502 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_129 : entry 407 449 44 14849 99653 16 16 40 87775 83623 4 8 486109 113502 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_130 : entry 407 449 44 14849 99653 16 16 40 83623 81187 4 8 462947 113502 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_132 : entry 407 449 44 14849 99653 16 16 40 81187 74730 4 8 448608 113502 141877 = true := by
  decide +kernel

private theorem partMini407k16v40_133 : entry 407 449 44 14849 99653 16 16 40 74730 70920 4 8 407205 113502 141877 = true := by
  decide +kernel

private theorem partMini407k16v40_134 : entry 407 449 44 14849 99653 16 16 40 70920 68634 4 8 379742 113502 141877 = true := by
  decide +kernel

private theorem partMini407k16v40_136 : entry 407 449 44 14849 99653 16 16 40 68634 65122 4 8 361797 113502 127689 = true := by
  decide +kernel

private theorem partMini407k16v40_137 : entry 407 449 44 14849 99653 16 16 40 65122 62831 5 8 331332 113502 127689 = true := by
  decide +kernel

private theorem partMini407k16v40_139 : entry 407 449 44 14849 99653 16 16 40 62831 60008 5 8 308883 113502 120595 = true := by
  decide +kernel

private theorem partMini407k16v40_140 : entry 407 449 44 14849 99653 16 16 40 60008 57796 5 8 276971 113502 120595 = true := by
  decide +kernel

private theorem partMini407k16v40_141 : entry 407 449 44 14849 99653 16 16 40 57796 55398 5 137228 246627 113502 120595 = true := by
  decide +kernel

private theorem partMini407k16v40_142 : entry 407 449 44 14849 99653 16 16 40 55398 49456 5 141828 202436 113502 120595 = true := by
  decide +kernel

private theorem chainMini407k16v40_143 : ChainAt 407 449 44 14849 99653 16 16 40 49456 113502 120595 :=
  ChainAt.close (by decide +kernel : min 120595 (Maple.exteriorCost 49456) < 113502)

private theorem partMini407k16v40_144 : entry 407 449 44 14849 99653 16 16 40 62831 59820 5 8 280185 120595 127689 = true := by
  decide +kernel

private theorem partMini407k16v40_145 : entry 407 449 44 14849 99653 16 16 40 59820 57216 5 8 235493 120595 127689 = true := by
  decide +kernel

private theorem partMini407k16v40_146 : entry 407 449 44 14849 99653 16 16 40 57216 50585 5 125553 170182 120595 127689 = true := by
  decide +kernel

private theorem chainMini407k16v40_147 : ChainAt 407 449 44 14849 99653 16 16 40 50585 120595 127689 :=
  ChainAt.close (by decide +kernel : min 127689 (Maple.exteriorCost 50585) < 120595)

private theorem chainMini407k16v40_138 : ChainAt 407 449 44 14849 99653 16 16 40 62831 113502 127689 :=
  ChainAt.split (mid:=120595) (ChainAt.cons partMini407k16v40_139 (ChainAt.cons partMini407k16v40_140 (ChainAt.cons partMini407k16v40_141 (ChainAt.cons partMini407k16v40_142 (chainMini407k16v40_143))))) (ChainAt.cons partMini407k16v40_144 (ChainAt.cons partMini407k16v40_145 (ChainAt.cons partMini407k16v40_146 (chainMini407k16v40_147))))

private theorem chainMini407k16v40_136 : ChainAt 407 449 44 14849 99653 16 16 40 68634 113502 127689 :=
  ChainAt.cons partMini407k16v40_136 (ChainAt.cons partMini407k16v40_137 (chainMini407k16v40_138))

private theorem partMini407k16v40_148 : entry 407 449 44 14849 99653 16 16 40 68634 65315 4 8 318504 127689 141877 = true := by
  decide +kernel

private theorem partMini407k16v40_149 : entry 407 449 44 14849 99653 16 16 40 65315 62513 5 8 279141 127689 141877 = true := by
  decide +kernel

private theorem partMini407k16v40_150 : entry 407 449 44 14849 99653 16 16 40 62513 59017 5 8 234968 127689 141877 = true := by
  decide +kernel

private theorem chainMini407k16v40_151 : ChainAt 407 449 44 14849 99653 16 16 40 59017 127689 141877 :=
  ChainAt.close (by decide +kernel : min 141877 (Maple.exteriorCost 59017) < 127689)

private theorem chainMini407k16v40_148 : ChainAt 407 449 44 14849 99653 16 16 40 68634 127689 141877 :=
  ChainAt.cons partMini407k16v40_148 (ChainAt.cons partMini407k16v40_149 (ChainAt.cons partMini407k16v40_150 (chainMini407k16v40_151)))

private theorem chainMini407k16v40_135 : ChainAt 407 449 44 14849 99653 16 16 40 68634 113502 141877 :=
  ChainAt.split (mid:=127689) (chainMini407k16v40_136) (chainMini407k16v40_148)

private theorem partMini407k16v40_152 : entry 407 449 44 14849 99653 16 16 40 81187 76798 4 8 391608 141877 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_153 : entry 407 449 44 14849 99653 16 16 40 76798 73347 4 8 353105 141877 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_154 : entry 407 449 44 14849 99653 16 16 40 73347 68876 4 8 316897 141877 170253 = true := by
  decide +kernel

private theorem partMini407k16v40_155 : entry 407 449 44 14849 99653 16 16 40 68876 63793 4 8 253369 141877 170253 = true := by
  decide +kernel

private theorem chainMini407k16v40_156 : ChainAt 407 449 44 14849 99653 16 16 40 63793 141877 170253 :=
  ChainAt.close (by decide +kernel : min 170253 (Maple.exteriorCost 63793) < 141877)

private theorem chainMini407k16v40_131 : ChainAt 407 449 44 14849 99653 16 16 40 81187 113502 170253 :=
  ChainAt.split (mid:=141877) (ChainAt.cons partMini407k16v40_132 (ChainAt.cons partMini407k16v40_133 (ChainAt.cons partMini407k16v40_134 (chainMini407k16v40_135)))) (ChainAt.cons partMini407k16v40_152 (ChainAt.cons partMini407k16v40_153 (ChainAt.cons partMini407k16v40_154 (ChainAt.cons partMini407k16v40_155 (chainMini407k16v40_156)))))

private theorem partMini407k16v40_157 : entry 407 449 44 14849 99653 16 16 40 104288 96910 3 8 497764 170253 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_158 : entry 407 449 44 14849 99653 16 16 40 96910 91375 4 8 448652 170253 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_159 : entry 407 449 44 14849 99653 16 16 40 91375 84303 4 8 405090 170253 227004 = true := by
  decide +kernel

private theorem partMini407k16v40_160 : entry 407 449 44 14849 99653 16 16 40 84303 76057 4 8 333041 170253 227004 = true := by
  decide +kernel

private theorem chainMini407k16v40_161 : ChainAt 407 449 44 14849 99653 16 16 40 76057 170253 227004 :=
  ChainAt.close (by decide +kernel : min 227004 (Maple.exteriorCost 76057) < 170253)

private theorem chainMini407k16v40_126 : ChainAt 407 449 44 14849 99653 16 16 40 104288 113502 227004 :=
  ChainAt.split (mid:=170253) (ChainAt.cons partMini407k16v40_127 (ChainAt.cons partMini407k16v40_128 (ChainAt.cons partMini407k16v40_129 (ChainAt.cons partMini407k16v40_130 (chainMini407k16v40_131))))) (ChainAt.cons partMini407k16v40_157 (ChainAt.cons partMini407k16v40_158 (ChainAt.cons partMini407k16v40_159 (ChainAt.cons partMini407k16v40_160 (chainMini407k16v40_161)))))

private theorem chainMini407k16v40_122 : ChainAt 407 449 44 14849 99653 16 16 40 130065 113502 227004 :=
  ChainAt.cons partMini407k16v40_122 (ChainAt.cons partMini407k16v40_123 (ChainAt.cons partMini407k16v40_124 (ChainAt.cons partMini407k16v40_125 (chainMini407k16v40_126))))

private theorem chainMini407k16v40_10 : ChainAt 407 449 44 14849 99653 16 16 40 161559 0 227004 :=
  ChainAt.split (mid:=113502) (ChainAt.cons partMini407k16v40_11 (ChainAt.cons partMini407k16v40_12 (chainMini407k16v40_13))) (ChainAt.cons partMini407k16v40_120 (ChainAt.cons partMini407k16v40_121 (chainMini407k16v40_122)))

private theorem partMini407k16v40_162 : entry 407 449 44 14849 99653 16 16 40 175473 162029 1 7 776693 227004 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_163 : entry 407 449 44 14849 99653 16 16 40 162029 147372 2 8 725124 227004 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_164 : entry 407 449 44 14849 99653 16 16 40 147372 132621 2 8 661952 227004 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_165 : entry 407 449 44 14849 99653 16 16 40 132621 119390 3 8 587285 227004 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_166 : entry 407 449 44 14849 99653 16 16 40 119390 106112 3 8 503517 227004 1000000 = true := by
  decide +kernel

private theorem partMini407k16v40_167 : entry 407 449 44 14849 99653 16 16 40 106112 91840 4 8 377730 227004 1000000 = true := by
  decide +kernel

private theorem chainMini407k16v40_168 : ChainAt 407 449 44 14849 99653 16 16 40 91840 227004 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 91840) < 227004)

private theorem chainMini407k16v40_6 : ChainAt 407 449 44 14849 99653 16 16 40 175473 0 1000000 :=
  ChainAt.split (mid:=227004) (ChainAt.cons partMini407k16v40_7 (ChainAt.cons partMini407k16v40_8 (ChainAt.cons partMini407k16v40_9 (chainMini407k16v40_10)))) (ChainAt.cons partMini407k16v40_162 (ChainAt.cons partMini407k16v40_163 (ChainAt.cons partMini407k16v40_164 (ChainAt.cons partMini407k16v40_165 (ChainAt.cons partMini407k16v40_166 (ChainAt.cons partMini407k16v40_167 (chainMini407k16v40_168)))))))

theorem coverMini407k16v40 : Covers 407 449 44 14849 99653 16 16 40 :=
  ChainAt.cons partMini407k16v40_0 (ChainAt.cons partMini407k16v40_1 (ChainAt.cons partMini407k16v40_2 (ChainAt.cons partMini407k16v40_3 (ChainAt.cons partMini407k16v40_4 (ChainAt.cons partMini407k16v40_5 (chainMini407k16v40_6))))))


private theorem gainMini407k16v40 : WorstPoint.Gram.checkGain false 16 29722 407 43 = true := by
  decide +kernel

private theorem tollMini407k16v40 : PairRay.CrestPrime.toll 407 449 16 449 ≤ 14849*407 := by
  decide +kernel

theorem rangeMini407k16v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 16 ≤ Y.card) (hY : Y.card ≤ 16) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=16) (H:=16) (p:=14849) (L:=99653) (m:=44) (v:=40) (P:=29722)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k16v40 (by decide) gainMini407k16v40
    (by decide) (by decide) coverMini407k16v40

end Conjectures.Erdos272.ShortBound.Glen
