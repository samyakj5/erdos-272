module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 15 and 15 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k15v40_0 : entry 407 449 44 14498 98648 15 15 40 254000 206953 1 7 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_1 : entry 407 449 44 14498 98648 15 15 40 206953 180201 1 7 912342 0 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_2 : entry 407 449 44 14498 98648 15 15 40 180201 165499 1 7 851502 0 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_3 : entry 407 449 44 14498 98648 15 15 40 165499 158735 1 7 816132 0 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_4 : entry 407 449 44 14498 98648 15 15 40 158735 156358 1 7 799332 0 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_6 : entry 407 449 44 14498 98648 15 15 40 156358 144717 2 7 793343 0 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_7 : entry 407 449 44 14498 98648 15 15 40 144717 136510 2 7 763334 0 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_8 : entry 407 449 44 14498 98648 15 15 40 136510 131283 2 7 741446 0 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_9 : entry 407 449 44 14498 98648 15 15 40 131283 128090 2 7 727160 0 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_10 : entry 407 449 44 14498 98648 15 15 40 128090 125517 2 7 718294 0 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_12 : entry 407 449 44 14498 98648 15 15 40 125517 105126 2 8 711068 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_13 : entry 407 449 44 14498 98648 15 15 40 105126 85984 3 8 650963 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_14 : entry 407 449 44 14498 98648 15 15 40 85984 75043 3 8 588961 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_15 : entry 407 449 44 14498 98648 15 15 40 75043 69429 3 8 550380 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_16 : entry 407 449 44 14498 98648 15 15 40 69429 66111 4 8 529488 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_17 : entry 407 449 44 14498 98648 15 15 40 66111 63926 4 8 516742 0 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_19 : entry 407 449 44 14498 98648 15 15 40 63926 51369 4 8 508172 0 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_20 : entry 407 449 44 14498 98648 15 15 40 51369 45219 4 8 455795 0 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_21 : entry 407 449 44 14498 98648 15 15 40 45219 42340 4 8 427796 0 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_23 : entry 407 449 44 14498 98648 15 15 40 42340 35356 5 8 414034 0 24248 = true := by
  decide +kernel

private theorem partMini407k15v40_24 : entry 407 449 44 14498 98648 15 15 40 35356 30602 4 429000 378564 0 24248 = true := by
  decide +kernel

private theorem partMini407k15v40_25 : entry 407 449 44 14498 98648 15 15 40 30602 22996 4 439575 352369 0 24248 = true := by
  decide +kernel

private theorem partMini407k15v40_26 : entry 407 449 44 14498 98648 15 15 40 22996 8051 4 9 305789 0 24248 = true := by
  decide +kernel

private theorem partMini407k15v40_27 : entry 407 449 44 14498 98648 15 15 40 8051 0 3 9 181955 0 24248 = true := by
  decide +kernel

private theorem partMini407k15v40_28 : entry 407 449 44 14498 98648 15 15 40 42340 39483 5 8 375248 24248 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_30 : entry 407 449 44 14498 98648 15 15 40 39483 34994 5 8 358447 24248 36372 = true := by
  decide +kernel

private theorem partMini407k15v40_31 : entry 407 449 44 14498 98648 15 15 40 34994 29532 4 382860 330176 24248 36372 = true := by
  decide +kernel

private theorem partMini407k15v40_32 : entry 407 449 44 14498 98648 15 15 40 29532 20440 4 394836 291739 24248 36372 = true := by
  decide +kernel

private theorem partMini407k15v40_33 : entry 407 449 44 14498 98648 15 15 40 20440 2941 4 9 210738 24248 36372 = true := by
  decide +kernel

private theorem chainMini407k15v40_34 : ChainAt 407 449 44 14498 98648 15 15 40 2941 24248 36372 :=
  ChainAt.close (by decide +kernel : min 36372 (Maple.exteriorCost 2941) < 24248)

private theorem chainMini407k15v40_32 : ChainAt 407 449 44 14498 98648 15 15 40 29532 24248 36372 :=
  ChainAt.cons partMini407k15v40_32 (ChainAt.cons partMini407k15v40_33 (chainMini407k15v40_34))

private theorem partMini407k15v40_35 : entry 407 449 44 14498 98648 15 15 40 39483 36859 5 8 333000 36372 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_36 : entry 407 449 44 14498 98648 15 15 40 36859 33458 4 355586 314581 36372 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_37 : entry 407 449 44 14498 98648 15 15 40 33458 27800 4 362935 288694 36372 48497 = true := by
  decide +kernel

private theorem partMini407k15v40_38 : entry 407 449 44 14498 98648 15 15 40 27800 17695 4 9 238319 36372 48497 = true := by
  decide +kernel

private theorem chainMini407k15v40_39 : ChainAt 407 449 44 14498 98648 15 15 40 17695 36372 48497 :=
  ChainAt.close (by decide +kernel : min 48497 (Maple.exteriorCost 17695) < 36372)

private theorem chainMini407k15v40_37 : ChainAt 407 449 44 14498 98648 15 15 40 33458 36372 48497 :=
  ChainAt.cons partMini407k15v40_37 (ChainAt.cons partMini407k15v40_38 (chainMini407k15v40_39))

private theorem chainMini407k15v40_29 : ChainAt 407 449 44 14498 98648 15 15 40 39483 24248 48497 :=
  ChainAt.split (mid:=36372) (ChainAt.cons partMini407k15v40_30 (ChainAt.cons partMini407k15v40_31 (chainMini407k15v40_32))) (ChainAt.cons partMini407k15v40_35 (ChainAt.cons partMini407k15v40_36 (chainMini407k15v40_37)))

private theorem chainMini407k15v40_22 : ChainAt 407 449 44 14498 98648 15 15 40 42340 0 48497 :=
  ChainAt.split (mid:=24248) (ChainAt.cons partMini407k15v40_23 (ChainAt.cons partMini407k15v40_24 (ChainAt.cons partMini407k15v40_25 (ChainAt.cons partMini407k15v40_26 (ChainAt.endAt partMini407k15v40_27))))) (ChainAt.cons partMini407k15v40_28 (chainMini407k15v40_29))

private theorem partMini407k15v40_40 : entry 407 449 44 14498 98648 15 15 40 63926 58827 4 8 452323 48497 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_41 : entry 407 449 44 14498 98648 15 15 40 58827 55873 4 8 426052 48497 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_43 : entry 407 449 44 14498 98648 15 15 40 55873 50471 4 8 409954 48497 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_44 : entry 407 449 44 14498 98648 15 15 40 50471 47576 4 8 378476 48497 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_46 : entry 407 449 44 14498 98648 15 15 40 47576 43864 5 8 360290 48497 60621 = true := by
  decide +kernel

private theorem partMini407k15v40_47 : entry 407 449 44 14498 98648 15 15 40 43864 41360 5 8 335275 48497 60621 = true := by
  decide +kernel

private theorem partMini407k15v40_49 : entry 407 449 44 14498 98648 15 15 40 41360 38617 5 8 317076 48497 54559 = true := by
  decide +kernel

private theorem partMini407k15v40_50 : entry 407 449 44 14498 98648 15 15 40 38617 35527 4 328755 295591 48497 54559 = true := by
  decide +kernel

private theorem partMini407k15v40_51 : entry 407 449 44 14498 98648 15 15 40 35527 30294 4 335353 268864 48497 54559 = true := by
  decide +kernel

private theorem partMini407k15v40_52 : entry 407 449 44 14498 98648 15 15 40 30294 21154 4 346635 213890 48497 54559 = true := by
  decide +kernel

private theorem chainMini407k15v40_53 : ChainAt 407 449 44 14498 98648 15 15 40 21154 48497 54559 :=
  ChainAt.close (by decide +kernel : min 54559 (Maple.exteriorCost 21154) < 48497)

private theorem partMini407k15v40_54 : entry 407 449 44 14498 98648 15 15 40 41360 38892 5 8 300573 54559 60621 = true := by
  decide +kernel

private theorem partMini407k15v40_55 : entry 407 449 44 14498 98648 15 15 40 38892 35976 4 316698 279381 54559 60621 = true := by
  decide +kernel

private theorem partMini407k15v40_56 : entry 407 449 44 14498 98648 15 15 40 35976 30959 4 322897 251386 54559 60621 = true := by
  decide +kernel

private theorem partMini407k15v40_57 : entry 407 449 44 14498 98648 15 15 40 30959 22087 4 333659 190081 54559 60621 = true := by
  decide +kernel

private theorem chainMini407k15v40_58 : ChainAt 407 449 44 14498 98648 15 15 40 22087 54559 60621 :=
  ChainAt.close (by decide +kernel : min 60621 (Maple.exteriorCost 22087) < 54559)

private theorem chainMini407k15v40_48 : ChainAt 407 449 44 14498 98648 15 15 40 41360 48497 60621 :=
  ChainAt.split (mid:=54559) (ChainAt.cons partMini407k15v40_49 (ChainAt.cons partMini407k15v40_50 (ChainAt.cons partMini407k15v40_51 (ChainAt.cons partMini407k15v40_52 (chainMini407k15v40_53))))) (ChainAt.cons partMini407k15v40_54 (ChainAt.cons partMini407k15v40_55 (ChainAt.cons partMini407k15v40_56 (ChainAt.cons partMini407k15v40_57 (chainMini407k15v40_58)))))

private theorem partMini407k15v40_59 : entry 407 449 44 14498 98648 15 15 40 47576 44480 5 8 332819 60621 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_60 : entry 407 449 44 14498 98648 15 15 40 44480 42311 5 8 308790 60621 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_62 : entry 407 449 44 14498 98648 15 15 40 42311 39765 5 8 290447 60621 66683 = true := by
  decide +kernel

private theorem partMini407k15v40_64 : entry 407 449 44 14498 98648 15 15 40 39765 36677 4 303417 266820 60621 63652 = true := by
  decide +kernel

private theorem partMini407k15v40_65 : entry 407 449 44 14498 98648 15 15 40 36677 31310 4 309947 233829 60621 63652 = true := by
  decide +kernel

private theorem partMini407k15v40_66 : entry 407 449 44 14498 98648 15 15 40 31310 21294 4 321405 150717 60621 63652 = true := by
  decide +kernel

private theorem chainMini407k15v40_67 : ChainAt 407 449 44 14498 98648 15 15 40 21294 60621 63652 :=
  ChainAt.close (by decide +kernel : min 63652 (Maple.exteriorCost 21294) < 60621)

private theorem partMini407k15v40_68 : entry 407 449 44 14498 98648 15 15 40 39765 36982 4 297713 255381 63652 66683 = true := by
  decide +kernel

private theorem partMini407k15v40_69 : entry 407 449 44 14498 98648 15 15 40 36982 32105 4 303585 223237 63652 66683 = true := by
  decide +kernel

private theorem partMini407k15v40_70 : entry 407 449 44 14498 98648 15 15 40 32105 22657 4 313965 138038 63652 66683 = true := by
  decide +kernel

private theorem chainMini407k15v40_71 : ChainAt 407 449 44 14498 98648 15 15 40 22657 63652 66683 :=
  ChainAt.close (by decide +kernel : min 66683 (Maple.exteriorCost 22657) < 63652)

private theorem chainMini407k15v40_63 : ChainAt 407 449 44 14498 98648 15 15 40 39765 60621 66683 :=
  ChainAt.split (mid:=63652) (ChainAt.cons partMini407k15v40_64 (ChainAt.cons partMini407k15v40_65 (ChainAt.cons partMini407k15v40_66 (chainMini407k15v40_67)))) (ChainAt.cons partMini407k15v40_68 (ChainAt.cons partMini407k15v40_69 (ChainAt.cons partMini407k15v40_70 (chainMini407k15v40_71))))

private theorem partMini407k15v40_72 : entry 407 449 44 14498 98648 15 15 40 42311 39803 5 8 269993 66683 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_74 : entry 407 449 44 14498 98648 15 15 40 39803 37326 4 291938 243231 66683 69714 = true := by
  decide +kernel

private theorem partMini407k15v40_75 : entry 407 449 44 14498 98648 15 15 40 37326 32897 4 297153 211958 66683 69714 = true := by
  decide +kernel

private theorem partMini407k15v40_76 : entry 407 449 44 14498 98648 15 15 40 32897 23491 4 306551 120842 66683 69714 = true := by
  decide +kernel

private theorem chainMini407k15v40_77 : ChainAt 407 449 44 14498 98648 15 15 40 23491 66683 69714 :=
  ChainAt.close (by decide +kernel : min 69714 (Maple.exteriorCost 23491) < 66683)

private theorem partMini407k15v40_78 : entry 407 449 44 14498 98648 15 15 40 39803 37422 5 8 229199 69714 72746 = true := by
  decide +kernel

private theorem partMini407k15v40_79 : entry 407 449 44 14498 98648 15 15 40 37422 33209 4 291255 195178 69714 72746 = true := by
  decide +kernel

private theorem chainMini407k15v40_80 : ChainAt 407 449 44 14498 98648 15 15 40 33209 69714 72746 :=
  ChainAt.close (by decide +kernel : min 72746 (Maple.exteriorCost 33209) < 69714)

private theorem chainMini407k15v40_73 : ChainAt 407 449 44 14498 98648 15 15 40 39803 66683 72746 :=
  ChainAt.split (mid:=69714) (ChainAt.cons partMini407k15v40_74 (ChainAt.cons partMini407k15v40_75 (ChainAt.cons partMini407k15v40_76 (chainMini407k15v40_77)))) (ChainAt.cons partMini407k15v40_78 (ChainAt.cons partMini407k15v40_79 (chainMini407k15v40_80)))

private theorem chainMini407k15v40_61 : ChainAt 407 449 44 14498 98648 15 15 40 42311 60621 72746 :=
  ChainAt.split (mid:=66683) (ChainAt.cons partMini407k15v40_62 (chainMini407k15v40_63)) (ChainAt.cons partMini407k15v40_72 (chainMini407k15v40_73))

private theorem chainMini407k15v40_45 : ChainAt 407 449 44 14498 98648 15 15 40 47576 48497 72746 :=
  ChainAt.split (mid:=60621) (ChainAt.cons partMini407k15v40_46 (ChainAt.cons partMini407k15v40_47 (chainMini407k15v40_48))) (ChainAt.cons partMini407k15v40_59 (ChainAt.cons partMini407k15v40_60 (chainMini407k15v40_61)))

private theorem partMini407k15v40_81 : entry 407 449 44 14498 98648 15 15 40 55873 52054 4 8 363850 72746 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_82 : entry 407 449 44 14498 98648 15 15 40 52054 49788 4 8 336045 72746 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_84 : entry 407 449 44 14498 98648 15 15 40 49788 46470 5 8 318047 72746 84870 = true := by
  decide +kernel

private theorem partMini407k15v40_85 : entry 407 449 44 14498 98648 15 15 40 46470 44027 5 8 288975 72746 84870 = true := by
  decide +kernel

private theorem partMini407k15v40_86 : entry 407 449 44 14498 98648 15 15 40 44027 42203 5 8 264741 72746 84870 = true := by
  decide +kernel

private theorem partMini407k15v40_88 : entry 407 449 44 14498 98648 15 15 40 42203 39775 5 8 244397 72746 78808 = true := by
  decide +kernel

private theorem partMini407k15v40_89 : entry 407 449 44 14498 98648 15 15 40 39775 37841 5 8 212724 72746 78808 = true := by
  decide +kernel

private theorem partMini407k15v40_90 : entry 407 449 44 14498 98648 15 15 40 37841 35999 4 284684 180906 72746 78808 = true := by
  decide +kernel

private theorem partMini407k15v40_91 : entry 407 449 44 14498 98648 15 15 40 35999 29751 4 288563 136858 72746 78808 = true := by
  decide +kernel

private theorem chainMini407k15v40_92 : ChainAt 407 449 44 14498 98648 15 15 40 29751 72746 78808 :=
  ChainAt.close (by decide +kernel : min 78808 (Maple.exteriorCost 29751) < 72746)

private theorem partMini407k15v40_93 : entry 407 449 44 14498 98648 15 15 40 42203 38920 5 8 213243 78808 84870 = true := by
  decide +kernel

private theorem partMini407k15v40_94 : entry 407 449 44 14498 98648 15 15 40 38920 35396 5 8 146690 78808 84870 = true := by
  decide +kernel

private theorem chainMini407k15v40_95 : ChainAt 407 449 44 14498 98648 15 15 40 35396 78808 84870 :=
  ChainAt.close (by decide +kernel : min 84870 (Maple.exteriorCost 35396) < 78808)

private theorem chainMini407k15v40_87 : ChainAt 407 449 44 14498 98648 15 15 40 42203 72746 84870 :=
  ChainAt.split (mid:=78808) (ChainAt.cons partMini407k15v40_88 (ChainAt.cons partMini407k15v40_89 (ChainAt.cons partMini407k15v40_90 (ChainAt.cons partMini407k15v40_91 (chainMini407k15v40_92))))) (ChainAt.cons partMini407k15v40_93 (ChainAt.cons partMini407k15v40_94 (chainMini407k15v40_95)))

private theorem chainMini407k15v40_86 : ChainAt 407 449 44 14498 98648 15 15 40 44027 72746 84870 :=
  ChainAt.cons partMini407k15v40_86 (chainMini407k15v40_87)

private theorem partMini407k15v40_96 : entry 407 449 44 14498 98648 15 15 40 49788 45359 5 8 278721 84870 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_97 : entry 407 449 44 14498 98648 15 15 40 45359 41499 5 8 224844 84870 96995 = true := by
  decide +kernel

private theorem partMini407k15v40_98 : entry 407 449 44 14498 98648 15 15 40 41499 36391 5 8 146183 84870 96995 = true := by
  decide +kernel

private theorem chainMini407k15v40_99 : ChainAt 407 449 44 14498 98648 15 15 40 36391 84870 96995 :=
  ChainAt.close (by decide +kernel : min 96995 (Maple.exteriorCost 36391) < 84870)

private theorem chainMini407k15v40_98 : ChainAt 407 449 44 14498 98648 15 15 40 41499 84870 96995 :=
  ChainAt.cons partMini407k15v40_98 (chainMini407k15v40_99)

private theorem chainMini407k15v40_83 : ChainAt 407 449 44 14498 98648 15 15 40 49788 72746 96995 :=
  ChainAt.split (mid:=84870) (ChainAt.cons partMini407k15v40_84 (ChainAt.cons partMini407k15v40_85 (chainMini407k15v40_86))) (ChainAt.cons partMini407k15v40_96 (ChainAt.cons partMini407k15v40_97 (chainMini407k15v40_98)))

private theorem chainMini407k15v40_42 : ChainAt 407 449 44 14498 98648 15 15 40 55873 48497 96995 :=
  ChainAt.split (mid:=72746) (ChainAt.cons partMini407k15v40_43 (ChainAt.cons partMini407k15v40_44 (chainMini407k15v40_45))) (ChainAt.cons partMini407k15v40_81 (ChainAt.cons partMini407k15v40_82 (chainMini407k15v40_83)))

private theorem chainMini407k15v40_18 : ChainAt 407 449 44 14498 98648 15 15 40 63926 0 96995 :=
  ChainAt.split (mid:=48497) (ChainAt.cons partMini407k15v40_19 (ChainAt.cons partMini407k15v40_20 (ChainAt.cons partMini407k15v40_21 (chainMini407k15v40_22)))) (ChainAt.cons partMini407k15v40_40 (ChainAt.cons partMini407k15v40_41 (chainMini407k15v40_42)))

private theorem chainMini407k15v40_13 : ChainAt 407 449 44 14498 98648 15 15 40 105126 0 96995 :=
  ChainAt.cons partMini407k15v40_13 (ChainAt.cons partMini407k15v40_14 (ChainAt.cons partMini407k15v40_15 (ChainAt.cons partMini407k15v40_16 (ChainAt.cons partMini407k15v40_17 (chainMini407k15v40_18)))))

private theorem partMini407k15v40_100 : entry 407 449 44 14498 98648 15 15 40 125517 107247 2 8 662954 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_101 : entry 407 449 44 14498 98648 15 15 40 107247 94318 3 8 593870 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_102 : entry 407 449 44 14498 98648 15 15 40 94318 86647 3 8 538460 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_103 : entry 407 449 44 14498 98648 15 15 40 86647 82078 3 8 501995 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_104 : entry 407 449 44 14498 98648 15 15 40 82078 77612 3 8 478613 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_105 : entry 407 449 44 14498 98648 15 15 40 77612 72820 4 8 454272 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_106 : entry 407 449 44 14498 98648 15 15 40 72820 67229 4 8 426142 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_107 : entry 407 449 44 14498 98648 15 15 40 67229 61666 4 8 389899 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_108 : entry 407 449 44 14498 98648 15 15 40 61666 56178 4 8 348658 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_109 : entry 407 449 44 14498 98648 15 15 40 56178 50588 4 8 299820 96995 193990 = true := by
  decide +kernel

private theorem partMini407k15v40_110 : entry 407 449 44 14498 98648 15 15 40 50588 44409 5 8 232800 96995 193990 = true := by
  decide +kernel

private theorem chainMini407k15v40_111 : ChainAt 407 449 44 14498 98648 15 15 40 44409 96995 193990 :=
  ChainAt.close (by decide +kernel : min 193990 (Maple.exteriorCost 44409) < 96995)

private theorem chainMini407k15v40_101 : ChainAt 407 449 44 14498 98648 15 15 40 107247 96995 193990 :=
  ChainAt.cons partMini407k15v40_101 (ChainAt.cons partMini407k15v40_102 (ChainAt.cons partMini407k15v40_103 (ChainAt.cons partMini407k15v40_104 (ChainAt.cons partMini407k15v40_105 (ChainAt.cons partMini407k15v40_106 (ChainAt.cons partMini407k15v40_107 (ChainAt.cons partMini407k15v40_108 (ChainAt.cons partMini407k15v40_109 (ChainAt.cons partMini407k15v40_110 (chainMini407k15v40_111))))))))))

private theorem chainMini407k15v40_11 : ChainAt 407 449 44 14498 98648 15 15 40 125517 0 193990 :=
  ChainAt.split (mid:=96995) (ChainAt.cons partMini407k15v40_12 (chainMini407k15v40_13)) (ChainAt.cons partMini407k15v40_100 (chainMini407k15v40_101))

private theorem partMini407k15v40_112 : entry 407 449 44 14498 98648 15 15 40 156358 138604 2 7 720975 193990 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_113 : entry 407 449 44 14498 98648 15 15 40 138604 121304 2 8 648229 193990 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_114 : entry 407 449 44 14498 98648 15 15 40 121304 106286 3 8 563734 193990 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_115 : entry 407 449 44 14498 98648 15 15 40 106286 90499 3 8 469979 193990 1000000 = true := by
  decide +kernel

private theorem partMini407k15v40_116 : entry 407 449 44 14498 98648 15 15 40 90499 71620 4 8 304417 193990 1000000 = true := by
  decide +kernel

private theorem chainMini407k15v40_117 : ChainAt 407 449 44 14498 98648 15 15 40 71620 193990 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 71620) < 193990)

private theorem chainMini407k15v40_5 : ChainAt 407 449 44 14498 98648 15 15 40 156358 0 1000000 :=
  ChainAt.split (mid:=193990) (ChainAt.cons partMini407k15v40_6 (ChainAt.cons partMini407k15v40_7 (ChainAt.cons partMini407k15v40_8 (ChainAt.cons partMini407k15v40_9 (ChainAt.cons partMini407k15v40_10 (chainMini407k15v40_11)))))) (ChainAt.cons partMini407k15v40_112 (ChainAt.cons partMini407k15v40_113 (ChainAt.cons partMini407k15v40_114 (ChainAt.cons partMini407k15v40_115 (ChainAt.cons partMini407k15v40_116 (chainMini407k15v40_117))))))

theorem coverMini407k15v40 : Covers 407 449 44 14498 98648 15 15 40 :=
  ChainAt.cons partMini407k15v40_0 (ChainAt.cons partMini407k15v40_1 (ChainAt.cons partMini407k15v40_2 (ChainAt.cons partMini407k15v40_3 (ChainAt.cons partMini407k15v40_4 (chainMini407k15v40_5)))))


private theorem gainMini407k15v40 : WorstPoint.Gram.checkGain false 15 27917 407 43 = true := by
  decide +kernel

private theorem tollMini407k15v40 : PairRay.CrestPrime.toll 407 449 15 449 ≤ 14498*407 := by
  decide +kernel

theorem rangeMini407k15v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 15 ≤ Y.card) (hY : Y.card ≤ 15) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=15) (H:=15) (p:=14498) (L:=98648) (m:=44) (v:=40) (P:=27917)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k15v40 (by decide) gainMini407k15v40
    (by decide) (by decide) coverMini407k15v40

end Conjectures.Erdos272.ShortBound.Glen
