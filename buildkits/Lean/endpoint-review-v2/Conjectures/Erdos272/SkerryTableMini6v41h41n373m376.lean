module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 41 and 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v41h41n373m376_0 : entry 373 376 41 6239 86290 6 6 41 254000 100100 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_1 : entry 373 376 41 6239 86290 6 6 41 100100 58627 1 4 636106 0 1000000 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_2 : entry 373 376 41 6239 86290 6 6 41 58627 50238 1 5 487595 0 1000000 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_4 : entry 373 376 41 6239 86290 6 6 41 50238 45600 1 6 451611 0 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_6 : entry 373 376 41 6239 86290 6 6 41 45600 43138 1 7 430418 0 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_9 : entry 373 376 41 6239 86290 6 6 41 43138 39989 2 7 418728 0 6631 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_10 : entry 373 376 41 6239 86290 6 6 41 39989 35875 2 7 403279 0 6631 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_11 : entry 373 376 41 6239 86290 6 6 41 35875 30151 2 7 382148 0 6631 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_12 : entry 373 376 41 6239 86290 6 6 41 30151 22158 2 7 350615 0 6631 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_13 : entry 373 376 41 6239 86290 6 6 41 22158 10045 2 7 301046 0 6631 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_14 : entry 373 376 41 6239 86290 6 6 41 10045 0 2 7 203784 0 6631 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_13 : ChainAt 373 376 41 6239 86290 6 6 41 22158 0 6631 :=
  ChainAt.cons partMini6v41h41n373m376_13 (ChainAt.endAt partMini6v41h41n373m376_14)

private theorem partMini6v41h41n373m376_15 : entry 373 376 41 6239 86290 6 6 41 43138 40675 2 7 409132 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_16 : entry 373 376 41 6239 86290 6 6 41 40675 37255 2 7 396594 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_17 : entry 373 376 41 6239 86290 6 6 41 37255 32874 2 7 378479 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_18 : entry 373 376 41 6239 86290 6 6 41 32874 26329 2 7 353881 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_19 : entry 373 376 41 6239 86290 6 6 41 26329 16744 2 7 313442 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_20 : entry 373 376 41 6239 86290 6 6 41 16744 3902 2 7 241823 6631 13263 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_21 : entry 373 376 41 6239 86290 6 6 41 3902 0 2 7 58853 6631 13263 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_19 : ChainAt 373 376 41 6239 86290 6 6 41 26329 6631 13263 :=
  ChainAt.cons partMini6v41h41n373m376_19 (ChainAt.cons partMini6v41h41n373m376_20 (ChainAt.endAt partMini6v41h41n373m376_21))

private theorem chainMini6v41h41n373m376_8 : ChainAt 373 376 41 6239 86290 6 6 41 43138 0 13263 :=
  ChainAt.split (mid:=6631) (ChainAt.cons partMini6v41h41n373m376_9 (ChainAt.cons partMini6v41h41n373m376_10 (ChainAt.cons partMini6v41h41n373m376_11 (ChainAt.cons partMini6v41h41n373m376_12 (chainMini6v41h41n373m376_13))))) (ChainAt.cons partMini6v41h41n373m376_15 (ChainAt.cons partMini6v41h41n373m376_16 (ChainAt.cons partMini6v41h41n373m376_17 (ChainAt.cons partMini6v41h41n373m376_18 (chainMini6v41h41n373m376_19)))))

private theorem partMini6v41h41n373m376_23 : entry 373 376 41 6239 86290 6 6 41 43138 41270 2 7 398961 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_24 : entry 373 376 41 6239 86290 6 6 41 41270 39102 2 7 389062 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_25 : entry 373 376 41 6239 86290 6 6 41 39102 35569 2 7 377233 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_26 : entry 373 376 41 6239 86290 6 6 41 35569 30927 2 7 357076 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_27 : entry 373 376 41 6239 86290 6 6 41 30927 24162 2 7 328620 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_28 : entry 373 376 41 6239 86290 6 6 41 24162 14662 2 7 281735 13263 19894 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_29 : entry 373 376 41 6239 86290 6 6 41 14662 2921 2 7 196314 13263 19894 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_30 : ChainAt 373 376 41 6239 86290 6 6 41 2921 13263 19894 :=
  ChainAt.close (by decide +kernel : min 19894 (Maple.exteriorCost 2921) < 13263)

private theorem chainMini6v41h41n373m376_27 : ChainAt 373 376 41 6239 86290 6 6 41 30927 13263 19894 :=
  ChainAt.cons partMini6v41h41n373m376_27 (ChainAt.cons partMini6v41h41n373m376_28 (ChainAt.cons partMini6v41h41n373m376_29 (chainMini6v41h41n373m376_30)))

private theorem partMini6v41h41n373m376_32 : entry 373 376 41 6239 86290 6 6 41 43138 40508 2 7 388139 19894 23210 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_33 : entry 373 376 41 6239 86290 6 6 41 40508 36952 2 7 373428 19894 23210 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_34 : entry 373 376 41 6239 86290 6 6 41 36952 31931 2 7 352494 19894 23210 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_35 : entry 373 376 41 6239 86290 6 6 41 31931 24713 2 7 320435 19894 23210 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_36 : entry 373 376 41 6239 86290 6 6 41 24713 14809 2 7 267072 19894 23210 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_37 : entry 373 376 41 6239 86290 6 6 41 14809 2985 2 7 164096 19894 23210 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_38 : ChainAt 373 376 41 6239 86290 6 6 41 2985 19894 23210 :=
  ChainAt.close (by decide +kernel : min 23210 (Maple.exteriorCost 2985) < 19894)

private theorem chainMini6v41h41n373m376_35 : ChainAt 373 376 41 6239 86290 6 6 41 31931 19894 23210 :=
  ChainAt.cons partMini6v41h41n373m376_35 (ChainAt.cons partMini6v41h41n373m376_36 (ChainAt.cons partMini6v41h41n373m376_37 (chainMini6v41h41n373m376_38)))

private theorem partMini6v41h41n373m376_39 : entry 373 376 41 6239 86290 6 6 41 43138 40959 2 7 382453 23210 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_40 : entry 373 376 41 6239 86290 6 6 41 40959 37878 2 7 369990 23210 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_41 : entry 373 376 41 6239 86290 6 6 41 37878 33412 2 7 351553 23210 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_42 : entry 373 376 41 6239 86290 6 6 41 33412 26810 2 7 322799 23210 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_43 : entry 373 376 41 6239 86290 6 6 41 26810 17851 2 7 274251 23210 26526 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_44 : entry 373 376 41 6239 86290 6 6 41 17851 6765 2 7 186303 23210 26526 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_45 : ChainAt 373 376 41 6239 86290 6 6 41 6765 23210 26526 :=
  ChainAt.close (by decide +kernel : min 26526 (Maple.exteriorCost 6765) < 23210)

private theorem chainMini6v41h41n373m376_42 : ChainAt 373 376 41 6239 86290 6 6 41 33412 23210 26526 :=
  ChainAt.cons partMini6v41h41n373m376_42 (ChainAt.cons partMini6v41h41n373m376_43 (ChainAt.cons partMini6v41h41n373m376_44 (chainMini6v41h41n373m376_45)))

private theorem chainMini6v41h41n373m376_31 : ChainAt 373 376 41 6239 86290 6 6 41 43138 19894 26526 :=
  ChainAt.split (mid:=23210) (ChainAt.cons partMini6v41h41n373m376_32 (ChainAt.cons partMini6v41h41n373m376_33 (ChainAt.cons partMini6v41h41n373m376_34 (chainMini6v41h41n373m376_35)))) (ChainAt.cons partMini6v41h41n373m376_39 (ChainAt.cons partMini6v41h41n373m376_40 (ChainAt.cons partMini6v41h41n373m376_41 (chainMini6v41h41n373m376_42))))

private theorem chainMini6v41h41n373m376_22 : ChainAt 373 376 41 6239 86290 6 6 41 43138 13263 26526 :=
  ChainAt.split (mid:=19894) (ChainAt.cons partMini6v41h41n373m376_23 (ChainAt.cons partMini6v41h41n373m376_24 (ChainAt.cons partMini6v41h41n373m376_25 (ChainAt.cons partMini6v41h41n373m376_26 (chainMini6v41h41n373m376_27))))) (chainMini6v41h41n373m376_31)

private theorem chainMini6v41h41n373m376_7 : ChainAt 373 376 41 6239 86290 6 6 41 43138 0 26526 :=
  ChainAt.split (mid:=13263) (chainMini6v41h41n373m376_8) (chainMini6v41h41n373m376_22)

private theorem partMini6v41h41n373m376_47 : entry 373 376 41 6239 86290 6 6 41 45600 43511 1 6 390487 26526 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_51 : entry 373 376 41 6239 86290 6 6 41 43511 41341 2 7 378710 26526 28183 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_52 : entry 373 376 41 6239 86290 6 6 41 41341 37833 2 7 366038 26526 28183 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_53 : entry 373 376 41 6239 86290 6 6 41 37833 32838 2 7 344477 26526 28183 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_54 : entry 373 376 41 6239 86290 6 6 41 32838 25711 2 7 310936 26526 28183 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_55 : entry 373 376 41 6239 86290 6 6 41 25711 16058 2 7 254573 26526 28183 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_56 : entry 373 376 41 6239 86290 6 6 41 16058 4585 2 7 138873 26526 28183 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_57 : ChainAt 373 376 41 6239 86290 6 6 41 4585 26526 28183 :=
  ChainAt.close (by decide +kernel : min 28183 (Maple.exteriorCost 4585) < 26526)

private theorem chainMini6v41h41n373m376_53 : ChainAt 373 376 41 6239 86290 6 6 41 37833 26526 28183 :=
  ChainAt.cons partMini6v41h41n373m376_53 (ChainAt.cons partMini6v41h41n373m376_54 (ChainAt.cons partMini6v41h41n373m376_55 (ChainAt.cons partMini6v41h41n373m376_56 (chainMini6v41h41n373m376_57))))

private theorem partMini6v41h41n373m376_58 : entry 373 376 41 6239 86290 6 6 41 43511 41131 2 7 375716 28183 29841 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_59 : entry 373 376 41 6239 86290 6 6 41 41131 37822 2 7 361597 28183 29841 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_60 : entry 373 376 41 6239 86290 6 6 41 37822 33090 2 7 340898 28183 29841 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_61 : entry 373 376 41 6239 86290 6 6 41 33090 26233 2 7 308624 28183 29841 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_62 : entry 373 376 41 6239 86290 6 6 41 26233 16902 2 7 253689 28183 29841 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_63 : entry 373 376 41 6239 86290 6 6 41 16902 5647 2 7 141227 28183 29841 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_64 : ChainAt 373 376 41 6239 86290 6 6 41 5647 28183 29841 :=
  ChainAt.close (by decide +kernel : min 29841 (Maple.exteriorCost 5647) < 28183)

private theorem chainMini6v41h41n373m376_60 : ChainAt 373 376 41 6239 86290 6 6 41 37822 28183 29841 :=
  ChainAt.cons partMini6v41h41n373m376_60 (ChainAt.cons partMini6v41h41n373m376_61 (ChainAt.cons partMini6v41h41n373m376_62 (ChainAt.cons partMini6v41h41n373m376_63 (chainMini6v41h41n373m376_64))))

private theorem chainMini6v41h41n373m376_50 : ChainAt 373 376 41 6239 86290 6 6 41 43511 26526 29841 :=
  ChainAt.split (mid:=28183) (ChainAt.cons partMini6v41h41n373m376_51 (ChainAt.cons partMini6v41h41n373m376_52 (chainMini6v41h41n373m376_53))) (ChainAt.cons partMini6v41h41n373m376_58 (ChainAt.cons partMini6v41h41n373m376_59 (chainMini6v41h41n373m376_60)))

private theorem partMini6v41h41n373m376_66 : entry 373 376 41 6239 86290 6 6 41 43511 41262 2 7 372664 29841 31499 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_67 : entry 373 376 41 6239 86290 6 6 41 41262 38127 2 7 359146 29841 31499 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_68 : entry 373 376 41 6239 86290 6 6 41 38127 33624 2 7 339307 29841 31499 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_69 : entry 373 376 41 6239 86290 6 6 41 33624 26970 2 7 308320 29841 31499 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_70 : entry 373 376 41 6239 86290 6 6 41 26970 17886 2 7 254735 29841 31499 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_71 : entry 373 376 41 6239 86290 6 6 41 17886 6881 2 7 146102 29841 31499 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_72 : ChainAt 373 376 41 6239 86290 6 6 41 6881 29841 31499 :=
  ChainAt.close (by decide +kernel : min 31499 (Maple.exteriorCost 6881) < 29841)

private theorem chainMini6v41h41n373m376_68 : ChainAt 373 376 41 6239 86290 6 6 41 38127 29841 31499 :=
  ChainAt.cons partMini6v41h41n373m376_68 (ChainAt.cons partMini6v41h41n373m376_69 (ChainAt.cons partMini6v41h41n373m376_70 (ChainAt.cons partMini6v41h41n373m376_71 (chainMini6v41h41n373m376_72))))

private theorem partMini6v41h41n373m376_73 : entry 373 376 41 6239 86290 6 6 41 43511 41581 2 7 369555 31499 33157 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_74 : entry 373 376 41 6239 86290 6 6 41 41581 38840 2 7 357817 31499 33157 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_75 : entry 373 376 41 6239 86290 6 6 41 38840 34715 2 7 340373 31499 33157 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_76 : entry 373 376 41 6239 86290 6 6 41 34715 28573 2 7 312059 31499 33157 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_77 : entry 373 376 41 6239 86290 6 6 41 28573 20110 2 7 263495 31499 33157 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_78 : entry 373 376 41 6239 86290 6 6 41 20110 9617 2 7 170606 31499 33157 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_79 : ChainAt 373 376 41 6239 86290 6 6 41 9617 31499 33157 :=
  ChainAt.close (by decide +kernel : min 33157 (Maple.exteriorCost 9617) < 31499)

private theorem chainMini6v41h41n373m376_75 : ChainAt 373 376 41 6239 86290 6 6 41 38840 31499 33157 :=
  ChainAt.cons partMini6v41h41n373m376_75 (ChainAt.cons partMini6v41h41n373m376_76 (ChainAt.cons partMini6v41h41n373m376_77 (ChainAt.cons partMini6v41h41n373m376_78 (chainMini6v41h41n373m376_79))))

private theorem chainMini6v41h41n373m376_65 : ChainAt 373 376 41 6239 86290 6 6 41 43511 29841 33157 :=
  ChainAt.split (mid:=31499) (ChainAt.cons partMini6v41h41n373m376_66 (ChainAt.cons partMini6v41h41n373m376_67 (chainMini6v41h41n373m376_68))) (ChainAt.cons partMini6v41h41n373m376_73 (ChainAt.cons partMini6v41h41n373m376_74 (chainMini6v41h41n373m376_75)))

private theorem chainMini6v41h41n373m376_49 : ChainAt 373 376 41 6239 86290 6 6 41 43511 26526 33157 :=
  ChainAt.split (mid:=29841) (chainMini6v41h41n373m376_50) (chainMini6v41h41n373m376_65)

private theorem partMini6v41h41n373m376_82 : entry 373 376 41 6239 86290 6 6 41 43511 41340 2 7 366384 33157 34815 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_83 : entry 373 376 41 6239 86290 6 6 41 41340 38312 2 7 352949 33157 34815 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_84 : entry 373 376 41 6239 86290 6 6 41 38312 33908 2 7 333196 33157 34815 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_85 : entry 373 376 41 6239 86290 6 6 41 33908 27432 2 7 301854 33157 34815 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_86 : entry 373 376 41 6239 86290 6 6 41 27432 18633 2 7 247473 33157 34815 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_87 : entry 373 376 41 6239 86290 6 6 41 18633 7820 2 7 133018 33157 34815 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_88 : ChainAt 373 376 41 6239 86290 6 6 41 7820 33157 34815 :=
  ChainAt.close (by decide +kernel : min 34815 (Maple.exteriorCost 7820) < 33157)

private theorem chainMini6v41h41n373m376_84 : ChainAt 373 376 41 6239 86290 6 6 41 38312 33157 34815 :=
  ChainAt.cons partMini6v41h41n373m376_84 (ChainAt.cons partMini6v41h41n373m376_85 (ChainAt.cons partMini6v41h41n373m376_86 (ChainAt.cons partMini6v41h41n373m376_87 (chainMini6v41h41n373m376_88))))

private theorem partMini6v41h41n373m376_89 : entry 373 376 41 6239 86290 6 6 41 43511 41475 2 7 363151 34815 36473 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_90 : entry 373 376 41 6239 86290 6 6 41 41475 38589 2 7 350371 34815 36473 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_91 : entry 373 376 41 6239 86290 6 6 41 38589 34337 2 7 331301 34815 36473 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_92 : entry 373 376 41 6239 86290 6 6 41 34337 28049 2 7 300695 34815 36473 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_93 : entry 373 376 41 6239 86290 6 6 41 28049 19413 2 7 247382 34815 36473 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_94 : entry 373 376 41 6239 86290 6 6 41 19413 8802 2 7 134244 34815 36473 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_95 : ChainAt 373 376 41 6239 86290 6 6 41 8802 34815 36473 :=
  ChainAt.close (by decide +kernel : min 36473 (Maple.exteriorCost 8802) < 34815)

private theorem chainMini6v41h41n373m376_91 : ChainAt 373 376 41 6239 86290 6 6 41 38589 34815 36473 :=
  ChainAt.cons partMini6v41h41n373m376_91 (ChainAt.cons partMini6v41h41n373m376_92 (ChainAt.cons partMini6v41h41n373m376_93 (ChainAt.cons partMini6v41h41n373m376_94 (chainMini6v41h41n373m376_95))))

private theorem chainMini6v41h41n373m376_81 : ChainAt 373 376 41 6239 86290 6 6 41 43511 33157 36473 :=
  ChainAt.split (mid:=34815) (ChainAt.cons partMini6v41h41n373m376_82 (ChainAt.cons partMini6v41h41n373m376_83 (chainMini6v41h41n373m376_84))) (ChainAt.cons partMini6v41h41n373m376_89 (ChainAt.cons partMini6v41h41n373m376_90 (chainMini6v41h41n373m376_91)))

private theorem partMini6v41h41n373m376_97 : entry 373 376 41 6239 86290 6 6 41 43511 41788 2 7 359852 36473 38131 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_98 : entry 373 376 41 6239 86290 6 6 41 41788 39255 2 6 348897 36473 38131 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_99 : entry 373 376 41 6239 86290 6 6 41 39255 35423 2 7 332048 36473 38131 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_100 : entry 373 376 41 6239 86290 6 6 41 35423 29910 2 7 304527 36473 38131 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_101 : entry 373 376 41 6239 86290 6 6 41 29910 22030 2 7 258952 36473 38131 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_102 : entry 373 376 41 6239 86290 6 6 41 22030 12194 2 7 168276 36473 38131 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_103 : ChainAt 373 376 41 6239 86290 6 6 41 12194 36473 38131 :=
  ChainAt.close (by decide +kernel : min 38131 (Maple.exteriorCost 12194) < 36473)

private theorem chainMini6v41h41n373m376_99 : ChainAt 373 376 41 6239 86290 6 6 41 39255 36473 38131 :=
  ChainAt.cons partMini6v41h41n373m376_99 (ChainAt.cons partMini6v41h41n373m376_100 (ChainAt.cons partMini6v41h41n373m376_101 (ChainAt.cons partMini6v41h41n373m376_102 (chainMini6v41h41n373m376_103))))

private theorem partMini6v41h41n373m376_104 : entry 373 376 41 6239 86290 6 6 41 43511 41452 2 7 356483 38131 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_105 : entry 373 376 41 6239 86290 6 6 41 41452 38544 2 7 343128 38131 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_106 : entry 373 376 41 6239 86290 6 6 41 38544 34259 2 7 323189 38131 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_107 : entry 373 376 41 6239 86290 6 6 41 34259 28007 2 7 290921 38131 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_108 : entry 373 376 41 6239 86290 6 6 41 28007 19579 2 7 234390 38131 39789 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_109 : entry 373 376 41 6239 86290 6 6 41 19579 8892 2 7 100694 38131 39789 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_110 : ChainAt 373 376 41 6239 86290 6 6 41 8892 38131 39789 :=
  ChainAt.close (by decide +kernel : min 39789 (Maple.exteriorCost 8892) < 38131)

private theorem chainMini6v41h41n373m376_106 : ChainAt 373 376 41 6239 86290 6 6 41 38544 38131 39789 :=
  ChainAt.cons partMini6v41h41n373m376_106 (ChainAt.cons partMini6v41h41n373m376_107 (ChainAt.cons partMini6v41h41n373m376_108 (ChainAt.cons partMini6v41h41n373m376_109 (chainMini6v41h41n373m376_110))))

private theorem chainMini6v41h41n373m376_96 : ChainAt 373 376 41 6239 86290 6 6 41 43511 36473 39789 :=
  ChainAt.split (mid:=38131) (ChainAt.cons partMini6v41h41n373m376_97 (ChainAt.cons partMini6v41h41n373m376_98 (chainMini6v41h41n373m376_99))) (ChainAt.cons partMini6v41h41n373m376_104 (ChainAt.cons partMini6v41h41n373m376_105 (chainMini6v41h41n373m376_106)))

private theorem chainMini6v41h41n373m376_80 : ChainAt 373 376 41 6239 86290 6 6 41 43511 33157 39789 :=
  ChainAt.split (mid:=36473) (chainMini6v41h41n373m376_81) (chainMini6v41h41n373m376_96)

private theorem chainMini6v41h41n373m376_48 : ChainAt 373 376 41 6239 86290 6 6 41 43511 26526 39789 :=
  ChainAt.split (mid:=33157) (chainMini6v41h41n373m376_49) (chainMini6v41h41n373m376_80)

private theorem partMini6v41h41n373m376_112 : entry 373 376 41 6239 86290 6 6 41 45600 43662 1 6 366241 39789 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_115 : entry 373 376 41 6239 86290 6 6 41 43662 41871 2 6 354014 39789 41447 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_116 : entry 373 376 41 6239 86290 6 6 41 41871 39250 2 6 342271 39789 41447 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_117 : entry 373 376 41 6239 86290 6 6 41 39250 35334 2 7 324202 39789 41447 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_118 : entry 373 376 41 6239 86290 6 6 41 35334 29762 2 7 294800 39789 41447 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_119 : entry 373 376 41 6239 86290 6 6 41 29762 21990 2 7 245739 39789 41447 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_120 : entry 373 376 41 6239 86290 6 6 41 21990 12032 2 7 142949 39789 41447 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_121 : ChainAt 373 376 41 6239 86290 6 6 41 12032 39789 41447 :=
  ChainAt.close (by decide +kernel : min 41447 (Maple.exteriorCost 12032) < 39789)

private theorem chainMini6v41h41n373m376_117 : ChainAt 373 376 41 6239 86290 6 6 41 39250 39789 41447 :=
  ChainAt.cons partMini6v41h41n373m376_117 (ChainAt.cons partMini6v41h41n373m376_118 (ChainAt.cons partMini6v41h41n373m376_119 (ChainAt.cons partMini6v41h41n373m376_120 (chainMini6v41h41n373m376_121))))

private theorem partMini6v41h41n373m376_122 : entry 373 376 41 6239 86290 6 6 41 43662 42108 2 6 350513 41447 43105 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_123 : entry 373 376 41 6239 86290 6 6 41 42108 39727 2 6 340173 41447 43105 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_124 : entry 373 376 41 6239 86290 6 6 41 39727 36112 2 7 323586 41447 43105 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_125 : entry 373 376 41 6239 86290 6 6 41 36112 30926 2 7 296320 41447 43105 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_126 : entry 373 376 41 6239 86290 6 6 41 30926 23737 2 7 251004 41447 43105 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_127 : entry 373 376 41 6239 86290 6 6 41 23737 14304 2 7 162135 41447 43105 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_128 : ChainAt 373 376 41 6239 86290 6 6 41 14304 41447 43105 :=
  ChainAt.close (by decide +kernel : min 43105 (Maple.exteriorCost 14304) < 41447)

private theorem chainMini6v41h41n373m376_124 : ChainAt 373 376 41 6239 86290 6 6 41 39727 41447 43105 :=
  ChainAt.cons partMini6v41h41n373m376_124 (ChainAt.cons partMini6v41h41n373m376_125 (ChainAt.cons partMini6v41h41n373m376_126 (ChainAt.cons partMini6v41h41n373m376_127 (chainMini6v41h41n373m376_128))))

private theorem chainMini6v41h41n373m376_114 : ChainAt 373 376 41 6239 86290 6 6 41 43662 39789 43105 :=
  ChainAt.split (mid:=41447) (ChainAt.cons partMini6v41h41n373m376_115 (ChainAt.cons partMini6v41h41n373m376_116 (chainMini6v41h41n373m376_117))) (ChainAt.cons partMini6v41h41n373m376_122 (ChainAt.cons partMini6v41h41n373m376_123 (chainMini6v41h41n373m376_124)))

private theorem partMini6v41h41n373m376_130 : entry 373 376 41 6239 86290 6 6 41 43662 42216 2 6 346932 43105 44763 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_131 : entry 373 376 41 6239 86290 6 6 41 42216 39951 2 6 337149 43105 44763 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_132 : entry 373 376 41 6239 86290 6 6 41 39951 36472 2 7 321125 43105 44763 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_133 : entry 373 376 41 6239 86290 6 6 41 36472 31479 2 7 294504 43105 44763 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_134 : entry 373 376 41 6239 86290 6 6 41 31479 24443 2 7 250312 43105 44763 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_135 : entry 373 376 41 6239 86290 6 6 41 24443 15170 2 7 162284 43105 44763 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_136 : ChainAt 373 376 41 6239 86290 6 6 41 15170 43105 44763 :=
  ChainAt.close (by decide +kernel : min 44763 (Maple.exteriorCost 15170) < 43105)

private theorem chainMini6v41h41n373m376_132 : ChainAt 373 376 41 6239 86290 6 6 41 39951 43105 44763 :=
  ChainAt.cons partMini6v41h41n373m376_132 (ChainAt.cons partMini6v41h41n373m376_133 (ChainAt.cons partMini6v41h41n373m376_134 (ChainAt.cons partMini6v41h41n373m376_135 (chainMini6v41h41n373m376_136))))

private theorem partMini6v41h41n373m376_137 : entry 373 376 41 6239 86290 6 6 41 43662 41980 2 6 343268 44763 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_138 : entry 373 376 41 6239 86290 6 6 41 41980 39451 2 6 331642 44763 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_139 : entry 373 376 41 6239 86290 6 6 41 39451 35697 2 6 313205 44763 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_140 : entry 373 376 41 6239 86290 6 6 41 35697 30339 2 7 283184 44763 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_141 : entry 373 376 41 6239 86290 6 6 41 30339 22970 2 7 232037 44763 46421 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_142 : entry 373 376 41 6239 86290 6 6 41 22970 13078 2 7 114111 44763 46421 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_143 : ChainAt 373 376 41 6239 86290 6 6 41 13078 44763 46421 :=
  ChainAt.close (by decide +kernel : min 46421 (Maple.exteriorCost 13078) < 44763)

private theorem chainMini6v41h41n373m376_139 : ChainAt 373 376 41 6239 86290 6 6 41 39451 44763 46421 :=
  ChainAt.cons partMini6v41h41n373m376_139 (ChainAt.cons partMini6v41h41n373m376_140 (ChainAt.cons partMini6v41h41n373m376_141 (ChainAt.cons partMini6v41h41n373m376_142 (chainMini6v41h41n373m376_143))))

private theorem chainMini6v41h41n373m376_129 : ChainAt 373 376 41 6239 86290 6 6 41 43662 43105 46421 :=
  ChainAt.split (mid:=44763) (ChainAt.cons partMini6v41h41n373m376_130 (ChainAt.cons partMini6v41h41n373m376_131 (chainMini6v41h41n373m376_132))) (ChainAt.cons partMini6v41h41n373m376_137 (ChainAt.cons partMini6v41h41n373m376_138 (chainMini6v41h41n373m376_139)))

private theorem chainMini6v41h41n373m376_113 : ChainAt 373 376 41 6239 86290 6 6 41 43662 39789 46421 :=
  ChainAt.split (mid:=43105) (chainMini6v41h41n373m376_114) (chainMini6v41h41n373m376_129)

private theorem partMini6v41h41n373m376_145 : entry 373 376 41 6239 86290 6 6 41 45600 43644 1 6 352597 46421 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_147 : entry 373 376 41 6239 86290 6 6 41 43644 42225 2 6 339391 46421 48079 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_148 : entry 373 376 41 6239 86290 6 6 41 42225 39991 2 6 329421 46421 48079 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_149 : entry 373 376 41 6239 86290 6 6 41 39991 36573 2 6 312961 46421 48079 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_150 : entry 373 376 41 6239 86290 6 6 41 36573 31705 2 6 285562 46421 48079 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_151 : entry 373 376 41 6239 86290 6 6 41 31705 24943 2 7 239842 46421 48079 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_152 : entry 373 376 41 6239 86290 6 6 41 24943 15773 2 7 145070 46421 48079 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_153 : ChainAt 373 376 41 6239 86290 6 6 41 15773 46421 48079 :=
  ChainAt.close (by decide +kernel : min 48079 (Maple.exteriorCost 15773) < 46421)

private theorem chainMini6v41h41n373m376_149 : ChainAt 373 376 41 6239 86290 6 6 41 39991 46421 48079 :=
  ChainAt.cons partMini6v41h41n373m376_149 (ChainAt.cons partMini6v41h41n373m376_150 (ChainAt.cons partMini6v41h41n373m376_151 (ChainAt.cons partMini6v41h41n373m376_152 (chainMini6v41h41n373m376_153))))

private theorem partMini6v41h41n373m376_154 : entry 373 376 41 6239 86290 6 6 41 43644 42297 2 6 335543 48079 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_155 : entry 373 376 41 6239 86290 6 6 41 42297 40165 2 6 325898 48079 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_156 : entry 373 376 41 6239 86290 6 6 41 40165 36834 2 6 309897 48079 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_157 : entry 373 376 41 6239 86290 6 6 41 36834 32092 2 6 282692 48079 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_158 : entry 373 376 41 6239 86290 6 6 41 32092 25318 2 7 237213 48079 49737 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_159 : entry 373 376 41 6239 86290 6 6 41 25318 16174 2 7 137585 48079 49737 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_160 : ChainAt 373 376 41 6239 86290 6 6 41 16174 48079 49737 :=
  ChainAt.close (by decide +kernel : min 49737 (Maple.exteriorCost 16174) < 48079)

private theorem chainMini6v41h41n373m376_156 : ChainAt 373 376 41 6239 86290 6 6 41 40165 48079 49737 :=
  ChainAt.cons partMini6v41h41n373m376_156 (ChainAt.cons partMini6v41h41n373m376_157 (ChainAt.cons partMini6v41h41n373m376_158 (ChainAt.cons partMini6v41h41n373m376_159 (chainMini6v41h41n373m376_160))))

private theorem chainMini6v41h41n373m376_146 : ChainAt 373 376 41 6239 86290 6 6 41 43644 46421 49737 :=
  ChainAt.split (mid:=48079) (ChainAt.cons partMini6v41h41n373m376_147 (ChainAt.cons partMini6v41h41n373m376_148 (chainMini6v41h41n373m376_149))) (ChainAt.cons partMini6v41h41n373m376_154 (ChainAt.cons partMini6v41h41n373m376_155 (chainMini6v41h41n373m376_156)))

private theorem partMini6v41h41n373m376_161 : entry 373 376 41 6239 86290 6 6 41 45600 43696 1 6 345304 49737 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_163 : entry 373 376 41 6239 86290 6 6 41 43696 42109 2 6 331969 49737 51395 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_164 : entry 373 376 41 6239 86290 6 6 41 42109 39691 2 6 320346 49737 51395 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_165 : entry 373 376 41 6239 86290 6 6 41 39691 36037 2 6 301595 49737 51395 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_166 : entry 373 376 41 6239 86290 6 6 41 36037 30720 2 7 270207 49737 51395 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_167 : entry 373 376 41 6239 86290 6 6 41 30720 23384 2 7 213943 49737 51395 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_168 : ChainAt 373 376 41 6239 86290 6 6 41 23384 49737 51395 :=
  ChainAt.close (by decide +kernel : min 51395 (Maple.exteriorCost 23384) < 49737)

private theorem chainMini6v41h41n373m376_165 : ChainAt 373 376 41 6239 86290 6 6 41 39691 49737 51395 :=
  ChainAt.cons partMini6v41h41n373m376_165 (ChainAt.cons partMini6v41h41n373m376_166 (ChainAt.cons partMini6v41h41n373m376_167 (chainMini6v41h41n373m376_168)))

private theorem partMini6v41h41n373m376_169 : entry 373 376 41 6239 86290 6 6 41 43696 42168 2 6 327924 51395 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_170 : entry 373 376 41 6239 86290 6 6 41 42168 39809 2 6 316499 51395 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_171 : entry 373 376 41 6239 86290 6 6 41 39809 36250 2 6 297809 51395 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_172 : entry 373 376 41 6239 86290 6 6 41 36250 31016 2 7 266511 51395 53053 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_173 : entry 373 376 41 6239 86290 6 6 41 31016 23755 2 7 209376 51395 53053 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_174 : ChainAt 373 376 41 6239 86290 6 6 41 23755 51395 53053 :=
  ChainAt.close (by decide +kernel : min 53053 (Maple.exteriorCost 23755) < 51395)

private theorem chainMini6v41h41n373m376_171 : ChainAt 373 376 41 6239 86290 6 6 41 39809 51395 53053 :=
  ChainAt.cons partMini6v41h41n373m376_171 (ChainAt.cons partMini6v41h41n373m376_172 (ChainAt.cons partMini6v41h41n373m376_173 (chainMini6v41h41n373m376_174)))

private theorem chainMini6v41h41n373m376_162 : ChainAt 373 376 41 6239 86290 6 6 41 43696 49737 53053 :=
  ChainAt.split (mid:=51395) (ChainAt.cons partMini6v41h41n373m376_163 (ChainAt.cons partMini6v41h41n373m376_164 (chainMini6v41h41n373m376_165))) (ChainAt.cons partMini6v41h41n373m376_169 (ChainAt.cons partMini6v41h41n373m376_170 (chainMini6v41h41n373m376_171)))

private theorem chainMini6v41h41n373m376_144 : ChainAt 373 376 41 6239 86290 6 6 41 45600 46421 53053 :=
  ChainAt.split (mid:=49737) (ChainAt.cons partMini6v41h41n373m376_145 (chainMini6v41h41n373m376_146)) (ChainAt.cons partMini6v41h41n373m376_161 (chainMini6v41h41n373m376_162))

private theorem chainMini6v41h41n373m376_111 : ChainAt 373 376 41 6239 86290 6 6 41 45600 39789 53053 :=
  ChainAt.split (mid:=46421) (ChainAt.cons partMini6v41h41n373m376_112 (chainMini6v41h41n373m376_113)) (chainMini6v41h41n373m376_144)

private theorem chainMini6v41h41n373m376_46 : ChainAt 373 376 41 6239 86290 6 6 41 45600 26526 53053 :=
  ChainAt.split (mid:=39789) (ChainAt.cons partMini6v41h41n373m376_47 (chainMini6v41h41n373m376_48)) (chainMini6v41h41n373m376_111)

private theorem chainMini6v41h41n373m376_5 : ChainAt 373 376 41 6239 86290 6 6 41 45600 0 53053 :=
  ChainAt.split (mid:=26526) (ChainAt.cons partMini6v41h41n373m376_6 (chainMini6v41h41n373m376_7)) (chainMini6v41h41n373m376_46)

private theorem partMini6v41h41n373m376_175 : entry 373 376 41 6239 86290 6 6 41 50238 46409 1 5 368894 53053 1000000 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_178 : entry 373 376 41 6239 86290 6 6 41 46409 44396 1 6 343345 53053 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_181 : entry 373 376 41 6239 86290 6 6 41 44396 43520 1 6 328954 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_182 : entry 373 376 41 6239 86290 6 6 41 43520 42138 2 6 322449 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_183 : entry 373 376 41 6239 86290 6 6 41 42138 39978 2 6 311849 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_184 : entry 373 376 41 6239 86290 6 6 41 39978 36964 2 6 294338 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_185 : entry 373 376 41 6239 86290 6 6 41 36964 32421 2 6 267491 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_186 : entry 373 376 41 6239 86290 6 6 41 32421 26034 2 7 218846 53053 55835 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_187 : entry 373 376 41 6239 86290 6 6 41 26034 16314 2 7 85450 53053 55835 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_188 : ChainAt 373 376 41 6239 86290 6 6 41 16314 53053 55835 :=
  ChainAt.close (by decide +kernel : min 55835 (Maple.exteriorCost 16314) < 53053)

private theorem chainMini6v41h41n373m376_184 : ChainAt 373 376 41 6239 86290 6 6 41 39978 53053 55835 :=
  ChainAt.cons partMini6v41h41n373m376_184 (ChainAt.cons partMini6v41h41n373m376_185 (ChainAt.cons partMini6v41h41n373m376_186 (ChainAt.cons partMini6v41h41n373m376_187 (chainMini6v41h41n373m376_188))))

private theorem partMini6v41h41n373m376_189 : entry 373 376 41 6239 86290 6 6 41 44396 43582 2 6 321908 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_190 : entry 373 376 41 6239 86290 6 6 41 43582 42604 2 6 315637 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_191 : entry 373 376 41 6239 86290 6 6 41 42604 40995 2 6 307893 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_192 : entry 373 376 41 6239 86290 6 6 41 40995 38573 2 6 294600 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_193 : entry 373 376 41 6239 86290 6 6 41 38573 34914 2 6 273038 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_194 : entry 373 376 41 6239 86290 6 6 41 34914 29428 2 7 235531 55835 58618 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_195 : entry 373 376 41 6239 86290 6 6 41 29428 21759 2 7 154875 55835 58618 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_196 : ChainAt 373 376 41 6239 86290 6 6 41 21759 55835 58618 :=
  ChainAt.close (by decide +kernel : min 58618 (Maple.exteriorCost 21759) < 55835)

private theorem chainMini6v41h41n373m376_192 : ChainAt 373 376 41 6239 86290 6 6 41 40995 55835 58618 :=
  ChainAt.cons partMini6v41h41n373m376_192 (ChainAt.cons partMini6v41h41n373m376_193 (ChainAt.cons partMini6v41h41n373m376_194 (ChainAt.cons partMini6v41h41n373m376_195 (chainMini6v41h41n373m376_196))))

private theorem chainMini6v41h41n373m376_180 : ChainAt 373 376 41 6239 86290 6 6 41 44396 53053 58618 :=
  ChainAt.split (mid:=55835) (ChainAt.cons partMini6v41h41n373m376_181 (ChainAt.cons partMini6v41h41n373m376_182 (ChainAt.cons partMini6v41h41n373m376_183 (chainMini6v41h41n373m376_184)))) (ChainAt.cons partMini6v41h41n373m376_189 (ChainAt.cons partMini6v41h41n373m376_190 (ChainAt.cons partMini6v41h41n373m376_191 (chainMini6v41h41n373m376_192))))

private theorem partMini6v41h41n373m376_198 : entry 373 376 41 6239 86290 6 6 41 44396 43719 2 6 314508 58618 61401 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_199 : entry 373 376 41 6239 86290 6 6 41 43719 42543 2 6 309088 58618 61401 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_200 : entry 373 376 41 6239 86290 6 6 41 42543 40654 2 6 299381 58618 61401 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_201 : entry 373 376 41 6239 86290 6 6 41 40654 37791 2 6 282896 58618 61401 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_202 : entry 373 376 41 6239 86290 6 6 41 37791 33366 2 6 255250 58618 61401 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_203 : entry 373 376 41 6239 86290 6 6 41 33366 26995 2 7 202181 58618 61401 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_204 : ChainAt 373 376 41 6239 86290 6 6 41 26995 58618 61401 :=
  ChainAt.close (by decide +kernel : min 61401 (Maple.exteriorCost 26995) < 58618)

private theorem chainMini6v41h41n373m376_201 : ChainAt 373 376 41 6239 86290 6 6 41 40654 58618 61401 :=
  ChainAt.cons partMini6v41h41n373m376_201 (ChainAt.cons partMini6v41h41n373m376_202 (ChainAt.cons partMini6v41h41n373m376_203 (chainMini6v41h41n373m376_204)))

private theorem partMini6v41h41n373m376_205 : entry 373 376 41 6239 86290 6 6 41 44396 43522 2 6 306711 61401 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_206 : entry 373 376 41 6239 86290 6 6 41 43522 42057 2 6 299376 61401 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_207 : entry 373 376 41 6239 86290 6 6 41 42057 39681 2 6 286537 61401 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_208 : entry 373 376 41 6239 86290 6 6 41 39681 36073 2 6 263964 61401 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_209 : entry 373 376 41 6239 86290 6 6 41 36073 30736 2 7 223670 61401 64184 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_210 : entry 373 376 41 6239 86290 6 6 41 30736 22876 2 7 127282 61401 64184 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_211 : ChainAt 373 376 41 6239 86290 6 6 41 22876 61401 64184 :=
  ChainAt.close (by decide +kernel : min 64184 (Maple.exteriorCost 22876) < 61401)

private theorem chainMini6v41h41n373m376_208 : ChainAt 373 376 41 6239 86290 6 6 41 39681 61401 64184 :=
  ChainAt.cons partMini6v41h41n373m376_208 (ChainAt.cons partMini6v41h41n373m376_209 (ChainAt.cons partMini6v41h41n373m376_210 (chainMini6v41h41n373m376_211)))

private theorem chainMini6v41h41n373m376_197 : ChainAt 373 376 41 6239 86290 6 6 41 44396 58618 64184 :=
  ChainAt.split (mid:=61401) (ChainAt.cons partMini6v41h41n373m376_198 (ChainAt.cons partMini6v41h41n373m376_199 (ChainAt.cons partMini6v41h41n373m376_200 (chainMini6v41h41n373m376_201)))) (ChainAt.cons partMini6v41h41n373m376_205 (ChainAt.cons partMini6v41h41n373m376_206 (ChainAt.cons partMini6v41h41n373m376_207 (chainMini6v41h41n373m376_208))))

private theorem chainMini6v41h41n373m376_179 : ChainAt 373 376 41 6239 86290 6 6 41 44396 53053 64184 :=
  ChainAt.split (mid:=58618) (chainMini6v41h41n373m376_180) (chainMini6v41h41n373m376_197)

private theorem partMini6v41h41n373m376_212 : entry 373 376 41 6239 86290 6 6 41 46409 44183 1 6 315284 64184 75316 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_215 : entry 373 376 41 6239 86290 6 6 41 44183 42869 2 6 296611 64184 66967 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_216 : entry 373 376 41 6239 86290 6 6 41 42869 40790 2 6 284838 64184 66967 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_217 : entry 373 376 41 6239 86290 6 6 41 40790 37462 2 6 264779 64184 66967 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_218 : entry 373 376 41 6239 86290 6 6 41 37462 32437 2 6 227517 64184 66967 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_219 : entry 373 376 41 6239 86290 6 6 41 32437 25302 2 7 141678 64184 66967 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_220 : ChainAt 373 376 41 6239 86290 6 6 41 25302 64184 66967 :=
  ChainAt.close (by decide +kernel : min 66967 (Maple.exteriorCost 25302) < 64184)

private theorem chainMini6v41h41n373m376_218 : ChainAt 373 376 41 6239 86290 6 6 41 37462 64184 66967 :=
  ChainAt.cons partMini6v41h41n373m376_218 (ChainAt.cons partMini6v41h41n373m376_219 (chainMini6v41h41n373m376_220))

private theorem partMini6v41h41n373m376_221 : entry 373 376 41 6239 86290 6 6 41 44183 42536 2 6 287747 66967 69750 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_222 : entry 373 376 41 6239 86290 6 6 41 42536 40044 2 6 272030 66967 69750 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_223 : entry 373 376 41 6239 86290 6 6 41 40044 36106 2 6 245591 66967 69750 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_224 : entry 373 376 41 6239 86290 6 6 41 36106 30389 2 7 192672 66967 69750 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_225 : ChainAt 373 376 41 6239 86290 6 6 41 30389 66967 69750 :=
  ChainAt.close (by decide +kernel : min 69750 (Maple.exteriorCost 30389) < 66967)

private theorem chainMini6v41h41n373m376_224 : ChainAt 373 376 41 6239 86290 6 6 41 36106 66967 69750 :=
  ChainAt.cons partMini6v41h41n373m376_224 (chainMini6v41h41n373m376_225)

private theorem chainMini6v41h41n373m376_214 : ChainAt 373 376 41 6239 86290 6 6 41 44183 64184 69750 :=
  ChainAt.split (mid:=66967) (ChainAt.cons partMini6v41h41n373m376_215 (ChainAt.cons partMini6v41h41n373m376_216 (ChainAt.cons partMini6v41h41n373m376_217 (chainMini6v41h41n373m376_218)))) (ChainAt.cons partMini6v41h41n373m376_221 (ChainAt.cons partMini6v41h41n373m376_222 (ChainAt.cons partMini6v41h41n373m376_223 (chainMini6v41h41n373m376_224))))

private theorem partMini6v41h41n373m376_227 : entry 373 376 41 6239 86290 6 6 41 44183 42221 2 6 278260 69750 72533 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_228 : entry 373 376 41 6239 86290 6 6 41 42221 39073 2 6 258150 69750 72533 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_229 : entry 373 376 41 6239 86290 6 6 41 39073 34522 2 6 220248 69750 72533 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_230 : entry 373 376 41 6239 86290 6 6 41 34522 27525 2 7 131847 69750 72533 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_231 : ChainAt 373 376 41 6239 86290 6 6 41 27525 69750 72533 :=
  ChainAt.close (by decide +kernel : min 72533 (Maple.exteriorCost 27525) < 69750)

private theorem chainMini6v41h41n373m376_230 : ChainAt 373 376 41 6239 86290 6 6 41 34522 69750 72533 :=
  ChainAt.cons partMini6v41h41n373m376_230 (chainMini6v41h41n373m376_231)

private theorem partMini6v41h41n373m376_232 : entry 373 376 41 6239 86290 6 6 41 44183 41947 2 6 268032 72533 75316 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_233 : entry 373 376 41 6239 86290 6 6 41 41947 38496 2 6 243149 72533 75316 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_234 : entry 373 376 41 6239 86290 6 6 41 38496 33357 2 7 194943 72533 75316 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_235 : ChainAt 373 376 41 6239 86290 6 6 41 33357 72533 75316 :=
  ChainAt.close (by decide +kernel : min 75316 (Maple.exteriorCost 33357) < 72533)

private theorem chainMini6v41h41n373m376_226 : ChainAt 373 376 41 6239 86290 6 6 41 44183 69750 75316 :=
  ChainAt.split (mid:=72533) (ChainAt.cons partMini6v41h41n373m376_227 (ChainAt.cons partMini6v41h41n373m376_228 (ChainAt.cons partMini6v41h41n373m376_229 (chainMini6v41h41n373m376_230)))) (ChainAt.cons partMini6v41h41n373m376_232 (ChainAt.cons partMini6v41h41n373m376_233 (ChainAt.cons partMini6v41h41n373m376_234 (chainMini6v41h41n373m376_235))))

private theorem chainMini6v41h41n373m376_213 : ChainAt 373 376 41 6239 86290 6 6 41 44183 64184 75316 :=
  ChainAt.split (mid:=69750) (chainMini6v41h41n373m376_214) (chainMini6v41h41n373m376_226)

private theorem chainMini6v41h41n373m376_177 : ChainAt 373 376 41 6239 86290 6 6 41 46409 53053 75316 :=
  ChainAt.split (mid:=64184) (ChainAt.cons partMini6v41h41n373m376_178 (chainMini6v41h41n373m376_179)) (ChainAt.cons partMini6v41h41n373m376_212 (chainMini6v41h41n373m376_213))

private theorem partMini6v41h41n373m376_236 : entry 373 376 41 6239 86290 6 6 41 46409 43904 1 6 280335 75316 1000000 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_239 : entry 373 376 41 6239 86290 6 6 41 43904 41708 2 6 253740 75316 79498 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_240 : entry 373 376 41 6239 86290 6 6 41 41708 38223 2 7 226544 75316 79498 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_241 : entry 373 376 41 6239 86290 6 6 41 38223 33128 2 7 167715 75316 79498 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_242 : ChainAt 373 376 41 6239 86290 6 6 41 33128 75316 79498 :=
  ChainAt.close (by decide +kernel : min 79498 (Maple.exteriorCost 33128) < 75316)

private theorem partMini6v41h41n373m376_243 : entry 373 376 41 6239 86290 6 6 41 43904 41338 2 6 234292 79498 83680 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_244 : entry 373 376 41 6239 86290 6 6 41 41338 37358 2 7 195420 79498 83680 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_245 : ChainAt 373 376 41 6239 86290 6 6 41 37358 79498 83680 :=
  ChainAt.close (by decide +kernel : min 83680 (Maple.exteriorCost 37358) < 79498)

private theorem chainMini6v41h41n373m376_238 : ChainAt 373 376 41 6239 86290 6 6 41 43904 75316 83680 :=
  ChainAt.split (mid:=79498) (ChainAt.cons partMini6v41h41n373m376_239 (ChainAt.cons partMini6v41h41n373m376_240 (ChainAt.cons partMini6v41h41n373m376_241 (chainMini6v41h41n373m376_242)))) (ChainAt.cons partMini6v41h41n373m376_243 (ChainAt.cons partMini6v41h41n373m376_244 (chainMini6v41h41n373m376_245)))

private theorem partMini6v41h41n373m376_247 : entry 373 376 41 6239 86290 6 6 41 43904 40881 2 7 210539 83680 87862 = true := by
  decide +kernel

private theorem partMini6v41h41n373m376_248 : entry 373 376 41 6239 86290 6 6 41 40881 35504 2 7 143285 83680 87862 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_249 : ChainAt 373 376 41 6239 86290 6 6 41 35504 83680 87862 :=
  ChainAt.close (by decide +kernel : min 87862 (Maple.exteriorCost 35504) < 83680)

private theorem partMini6v41h41n373m376_250 : entry 373 376 41 6239 86290 6 6 41 43904 40434 2 7 178442 87862 1000000 = true := by
  decide +kernel

private theorem chainMini6v41h41n373m376_251 : ChainAt 373 376 41 6239 86290 6 6 41 40434 87862 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 40434) < 87862)

private theorem chainMini6v41h41n373m376_246 : ChainAt 373 376 41 6239 86290 6 6 41 43904 83680 1000000 :=
  ChainAt.split (mid:=87862) (ChainAt.cons partMini6v41h41n373m376_247 (ChainAt.cons partMini6v41h41n373m376_248 (chainMini6v41h41n373m376_249))) (ChainAt.cons partMini6v41h41n373m376_250 (chainMini6v41h41n373m376_251))

private theorem chainMini6v41h41n373m376_237 : ChainAt 373 376 41 6239 86290 6 6 41 43904 75316 1000000 :=
  ChainAt.split (mid:=83680) (chainMini6v41h41n373m376_238) (chainMini6v41h41n373m376_246)

private theorem chainMini6v41h41n373m376_176 : ChainAt 373 376 41 6239 86290 6 6 41 46409 53053 1000000 :=
  ChainAt.split (mid:=75316) (chainMini6v41h41n373m376_177) (ChainAt.cons partMini6v41h41n373m376_236 (chainMini6v41h41n373m376_237))

private theorem chainMini6v41h41n373m376_3 : ChainAt 373 376 41 6239 86290 6 6 41 50238 0 1000000 :=
  ChainAt.split (mid:=53053) (ChainAt.cons partMini6v41h41n373m376_4 (chainMini6v41h41n373m376_5)) (ChainAt.cons partMini6v41h41n373m376_175 (chainMini6v41h41n373m376_176))

theorem coverMini6v41h41n373m376 : Covers 373 376 41 6239 86290 6 6 41 :=
  ChainAt.cons partMini6v41h41n373m376_0 (ChainAt.cons partMini6v41h41n373m376_1 (ChainAt.cons partMini6v41h41n373m376_2 (chainMini6v41h41n373m376_3)))

private theorem gainMini6v41h41n373m376 : WorstPoint.Gram.checkGain false 6 5637 373 4 = true := by
  decide +kernel

private theorem tollMini6v41h41n373m376 : PairRay.CrestPrime.toll 373 376 6 376 ≤ 6239*373 := by
  decide +kernel

theorem rangeMini6v41h41n373m376 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 373 ≤ n) (hM : n ≤ 376)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 41 ≤ B.card) (hB : B.card ≤ 41) :
    F.card ≤ szabo n :=
  finish (N:=373) (M:=376) (k:=6) (H:=6) (p:=6239) (L:=86290) (m:=41) (v:=41) (P:=5637)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v41h41n373m376 (by decide) gainMini6v41h41n373m376
    (by decide) (by decide) coverMini6v41h41n373m376

end Conjectures.Erdos272.ShortBound.Skerry
