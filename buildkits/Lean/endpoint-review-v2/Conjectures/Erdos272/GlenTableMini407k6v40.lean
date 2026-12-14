module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 6 and 6 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k6v40_0 : entry 407 421 44 6162 85773 6 6 40 254000 99402 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_1 : entry 407 421 44 6162 85773 6 6 40 99402 57766 1 4 633062 0 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_2 : entry 407 421 44 6162 85773 6 6 40 57766 48854 1 5 483192 0 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_3 : entry 407 421 44 6162 85773 6 6 40 48854 46750 1 5 444559 0 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_5 : entry 407 421 44 6162 85773 6 6 40 46750 43106 1 5 434935 0 49168 = true := by
  decide +kernel

private theorem partMini407k6v40_7 : entry 407 421 44 6162 85773 6 6 40 43106 40847 1 6 417740 0 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_10 : entry 407 421 44 6162 85773 6 6 40 40847 36918 2 7 406713 0 6146 = true := by
  decide +kernel

private theorem partMini407k6v40_11 : entry 407 421 44 6162 85773 6 6 40 36918 31433 2 7 386782 0 6146 = true := by
  decide +kernel

private theorem partMini407k6v40_12 : entry 407 421 44 6162 85773 6 6 40 31433 23741 2 7 357088 0 6146 = true := by
  decide +kernel

private theorem partMini407k6v40_13 : entry 407 421 44 6162 85773 6 6 40 23741 11861 2 7 310663 0 6146 = true := by
  decide +kernel

private theorem partMini407k6v40_14 : entry 407 421 44 6162 85773 6 6 40 11861 0 2 7 220317 0 6146 = true := by
  decide +kernel

private theorem chainMini407k6v40_13 : ChainAt 407 421 44 6162 85773 6 6 40 23741 0 6146 :=
  ChainAt.cons partMini407k6v40_13 (ChainAt.endAt partMini407k6v40_14)

private theorem partMini407k6v40_15 : entry 407 421 44 6162 85773 6 6 40 40847 37615 2 6 397406 6146 12292 = true := by
  decide +kernel

private theorem partMini407k6v40_16 : entry 407 421 44 6162 85773 6 6 40 37615 32954 2 6 380407 6146 12292 = true := by
  decide +kernel

private theorem partMini407k6v40_17 : entry 407 421 44 6162 85773 6 6 40 32954 26612 2 7 354424 6146 12292 = true := by
  decide +kernel

private theorem partMini407k6v40_18 : entry 407 421 44 6162 85773 6 6 40 26612 17088 2 7 315557 6146 12292 = true := by
  decide +kernel

private theorem partMini407k6v40_19 : entry 407 421 44 6162 85773 6 6 40 17088 3536 2 7 245496 6146 12292 = true := by
  decide +kernel

private theorem partMini407k6v40_20 : entry 407 421 44 6162 85773 6 6 40 3536 0 2 7 52118 6146 12292 = true := by
  decide +kernel

private theorem chainMini407k6v40_18 : ChainAt 407 421 44 6162 85773 6 6 40 26612 6146 12292 :=
  ChainAt.cons partMini407k6v40_18 (ChainAt.cons partMini407k6v40_19 (ChainAt.endAt partMini407k6v40_20))

private theorem chainMini407k6v40_9 : ChainAt 407 421 44 6162 85773 6 6 40 40847 0 12292 :=
  ChainAt.split (mid:=6146) (ChainAt.cons partMini407k6v40_10 (ChainAt.cons partMini407k6v40_11 (ChainAt.cons partMini407k6v40_12 (chainMini407k6v40_13)))) (ChainAt.cons partMini407k6v40_15 (ChainAt.cons partMini407k6v40_16 (ChainAt.cons partMini407k6v40_17 (chainMini407k6v40_18))))

private theorem partMini407k6v40_22 : entry 407 421 44 6162 85773 6 6 40 40847 38010 2 6 387559 12292 18438 = true := by
  decide +kernel

private theorem partMini407k6v40_23 : entry 407 421 44 6162 85773 6 6 40 38010 34257 2 6 372014 12292 18438 = true := by
  decide +kernel

private theorem partMini407k6v40_24 : entry 407 421 44 6162 85773 6 6 40 34257 28490 2 7 350344 12292 18438 = true := by
  decide +kernel

private theorem partMini407k6v40_25 : entry 407 421 44 6162 85773 6 6 40 28490 20331 2 7 314003 12292 18438 = true := by
  decide +kernel

private theorem partMini407k6v40_26 : entry 407 421 44 6162 85773 6 6 40 20331 8768 2 7 253311 12292 18438 = true := by
  decide +kernel

private theorem partMini407k6v40_27 : entry 407 421 44 6162 85773 6 6 40 8768 0 2 7 117938 12292 18438 = true := by
  decide +kernel

private theorem chainMini407k6v40_25 : ChainAt 407 421 44 6162 85773 6 6 40 28490 12292 18438 :=
  ChainAt.cons partMini407k6v40_25 (ChainAt.cons partMini407k6v40_26 (ChainAt.endAt partMini407k6v40_27))

private theorem partMini407k6v40_28 : entry 407 421 44 6162 85773 6 6 40 40847 38526 2 6 377101 18438 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_29 : entry 407 421 44 6162 85773 6 6 40 38526 35400 2 6 363820 18438 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_30 : entry 407 421 44 6162 85773 6 6 40 35400 30802 2 6 345074 18438 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_31 : entry 407 421 44 6162 85773 6 6 40 30802 24065 2 7 315340 18438 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_32 : entry 407 421 44 6162 85773 6 6 40 24065 14448 2 7 265323 18438 24584 = true := by
  decide +kernel

private theorem partMini407k6v40_33 : entry 407 421 44 6162 85773 6 6 40 14448 2544 2 7 166733 18438 24584 = true := by
  decide +kernel

private theorem chainMini407k6v40_34 : ChainAt 407 421 44 6162 85773 6 6 40 2544 18438 24584 :=
  ChainAt.close (by decide +kernel : min 24584 (Maple.exteriorCost 2544) < 18438)

private theorem chainMini407k6v40_31 : ChainAt 407 421 44 6162 85773 6 6 40 30802 18438 24584 :=
  ChainAt.cons partMini407k6v40_31 (ChainAt.cons partMini407k6v40_32 (ChainAt.cons partMini407k6v40_33 (chainMini407k6v40_34)))

private theorem chainMini407k6v40_21 : ChainAt 407 421 44 6162 85773 6 6 40 40847 12292 24584 :=
  ChainAt.split (mid:=18438) (ChainAt.cons partMini407k6v40_22 (ChainAt.cons partMini407k6v40_23 (ChainAt.cons partMini407k6v40_24 (chainMini407k6v40_25)))) (ChainAt.cons partMini407k6v40_28 (ChainAt.cons partMini407k6v40_29 (ChainAt.cons partMini407k6v40_30 (chainMini407k6v40_31))))

private theorem chainMini407k6v40_8 : ChainAt 407 421 44 6162 85773 6 6 40 40847 0 24584 :=
  ChainAt.split (mid:=12292) (chainMini407k6v40_9) (chainMini407k6v40_21)

private theorem partMini407k6v40_36 : entry 407 421 44 6162 85773 6 6 40 43106 41173 1 6 379023 24584 36876 = true := by
  decide +kernel

private theorem partMini407k6v40_38 : entry 407 421 44 6162 85773 6 6 40 41173 39230 2 6 367861 24584 30730 = true := by
  decide +kernel

private theorem partMini407k6v40_39 : entry 407 421 44 6162 85773 6 6 40 39230 36507 2 6 356260 24584 30730 = true := by
  decide +kernel

private theorem partMini407k6v40_40 : entry 407 421 44 6162 85773 6 6 40 36507 32398 2 6 339277 24584 30730 = true := by
  decide +kernel

private theorem partMini407k6v40_41 : entry 407 421 44 6162 85773 6 6 40 32398 26297 2 6 311739 24584 30730 = true := by
  decide +kernel

private theorem partMini407k6v40_42 : entry 407 421 44 6162 85773 6 6 40 26297 17793 2 7 265043 24584 30730 = true := by
  decide +kernel

private theorem partMini407k6v40_43 : entry 407 421 44 6162 85773 6 6 40 17793 6904 2 7 177445 24584 30730 = true := by
  decide +kernel

private theorem chainMini407k6v40_44 : ChainAt 407 421 44 6162 85773 6 6 40 6904 24584 30730 :=
  ChainAt.close (by decide +kernel : min 30730 (Maple.exteriorCost 6904) < 24584)

private theorem chainMini407k6v40_41 : ChainAt 407 421 44 6162 85773 6 6 40 32398 24584 30730 :=
  ChainAt.cons partMini407k6v40_41 (ChainAt.cons partMini407k6v40_42 (ChainAt.cons partMini407k6v40_43 (chainMini407k6v40_44)))

private theorem partMini407k6v40_46 : entry 407 421 44 6162 85773 6 6 40 41173 38568 2 6 355994 30730 33803 = true := by
  decide +kernel

private theorem partMini407k6v40_47 : entry 407 421 44 6162 85773 6 6 40 38568 34679 2 6 339427 30730 33803 = true := by
  decide +kernel

private theorem partMini407k6v40_48 : entry 407 421 44 6162 85773 6 6 40 34679 29186 2 6 312874 30730 33803 = true := by
  decide +kernel

private theorem partMini407k6v40_49 : entry 407 421 44 6162 85773 6 6 40 29186 20981 2 6 270356 30730 33803 = true := by
  decide +kernel

private theorem partMini407k6v40_50 : entry 407 421 44 6162 85773 6 6 40 20981 10305 2 7 186228 30730 33803 = true := by
  decide +kernel

private theorem chainMini407k6v40_51 : ChainAt 407 421 44 6162 85773 6 6 40 10305 30730 33803 :=
  ChainAt.close (by decide +kernel : min 33803 (Maple.exteriorCost 10305) < 30730)

private theorem chainMini407k6v40_48 : ChainAt 407 421 44 6162 85773 6 6 40 34679 30730 33803 :=
  ChainAt.cons partMini407k6v40_48 (ChainAt.cons partMini407k6v40_49 (ChainAt.cons partMini407k6v40_50 (chainMini407k6v40_51)))

private theorem partMini407k6v40_52 : entry 407 421 44 6162 85773 6 6 40 41173 38490 2 6 349718 33803 36876 = true := by
  decide +kernel

private theorem partMini407k6v40_53 : entry 407 421 44 6162 85773 6 6 40 38490 34895 2 6 332102 33803 36876 = true := by
  decide +kernel

private theorem partMini407k6v40_54 : entry 407 421 44 6162 85773 6 6 40 34895 29365 2 6 306704 33803 36876 = true := by
  decide +kernel

private theorem partMini407k6v40_55 : entry 407 421 44 6162 85773 6 6 40 29365 21257 2 6 262128 33803 36876 = true := by
  decide +kernel

private theorem partMini407k6v40_56 : entry 407 421 44 6162 85773 6 6 40 21257 10756 2 7 172556 33803 36876 = true := by
  decide +kernel

private theorem chainMini407k6v40_57 : ChainAt 407 421 44 6162 85773 6 6 40 10756 33803 36876 :=
  ChainAt.close (by decide +kernel : min 36876 (Maple.exteriorCost 10756) < 33803)

private theorem chainMini407k6v40_54 : ChainAt 407 421 44 6162 85773 6 6 40 34895 33803 36876 :=
  ChainAt.cons partMini407k6v40_54 (ChainAt.cons partMini407k6v40_55 (ChainAt.cons partMini407k6v40_56 (chainMini407k6v40_57)))

private theorem chainMini407k6v40_45 : ChainAt 407 421 44 6162 85773 6 6 40 41173 30730 36876 :=
  ChainAt.split (mid:=33803) (ChainAt.cons partMini407k6v40_46 (ChainAt.cons partMini407k6v40_47 (chainMini407k6v40_48))) (ChainAt.cons partMini407k6v40_52 (ChainAt.cons partMini407k6v40_53 (chainMini407k6v40_54)))

private theorem chainMini407k6v40_37 : ChainAt 407 421 44 6162 85773 6 6 40 41173 24584 36876 :=
  ChainAt.split (mid:=30730) (ChainAt.cons partMini407k6v40_38 (ChainAt.cons partMini407k6v40_39 (ChainAt.cons partMini407k6v40_40 (chainMini407k6v40_41)))) (chainMini407k6v40_45)

private theorem partMini407k6v40_60 : entry 407 421 44 6162 85773 6 6 40 43106 41024 1 6 355655 36876 39949 = true := by
  decide +kernel

private theorem partMini407k6v40_61 : entry 407 421 44 6162 85773 6 6 40 41024 38653 2 6 342203 36876 39949 = true := by
  decide +kernel

private theorem partMini407k6v40_62 : entry 407 421 44 6162 85773 6 6 40 38653 35014 2 6 326117 36876 39949 = true := by
  decide +kernel

private theorem partMini407k6v40_63 : entry 407 421 44 6162 85773 6 6 40 35014 29443 2 6 299499 36876 39949 = true := by
  decide +kernel

private theorem partMini407k6v40_64 : entry 407 421 44 6162 85773 6 6 40 29443 21446 2 7 252402 36876 39949 = true := by
  decide +kernel

private theorem partMini407k6v40_65 : entry 407 421 44 6162 85773 6 6 40 21446 11141 2 7 155100 36876 39949 = true := by
  decide +kernel

private theorem chainMini407k6v40_66 : ChainAt 407 421 44 6162 85773 6 6 40 11141 36876 39949 :=
  ChainAt.close (by decide +kernel : min 39949 (Maple.exteriorCost 11141) < 36876)

private theorem chainMini407k6v40_63 : ChainAt 407 421 44 6162 85773 6 6 40 35014 36876 39949 :=
  ChainAt.cons partMini407k6v40_63 (ChainAt.cons partMini407k6v40_64 (ChainAt.cons partMini407k6v40_65 (chainMini407k6v40_66)))

private theorem partMini407k6v40_67 : entry 407 421 44 6162 85773 6 6 40 43106 41220 1 6 349242 39949 43022 = true := by
  decide +kernel

private theorem partMini407k6v40_68 : entry 407 421 44 6162 85773 6 6 40 41220 38928 2 6 336691 39949 43022 = true := by
  decide +kernel

private theorem partMini407k6v40_69 : entry 407 421 44 6162 85773 6 6 40 38928 35380 2 6 320676 39949 43022 = true := by
  decide +kernel

private theorem partMini407k6v40_70 : entry 407 421 44 6162 85773 6 6 40 35380 30243 2 6 293881 39949 43022 = true := by
  decide +kernel

private theorem partMini407k6v40_71 : entry 407 421 44 6162 85773 6 6 40 30243 22719 2 6 249016 39949 43022 = true := by
  decide +kernel

private theorem partMini407k6v40_72 : entry 407 421 44 6162 85773 6 6 40 22719 12776 2 7 154583 39949 43022 = true := by
  decide +kernel

private theorem chainMini407k6v40_73 : ChainAt 407 421 44 6162 85773 6 6 40 12776 39949 43022 :=
  ChainAt.close (by decide +kernel : min 43022 (Maple.exteriorCost 12776) < 39949)

private theorem chainMini407k6v40_70 : ChainAt 407 421 44 6162 85773 6 6 40 35380 39949 43022 :=
  ChainAt.cons partMini407k6v40_70 (ChainAt.cons partMini407k6v40_71 (ChainAt.cons partMini407k6v40_72 (chainMini407k6v40_73)))

private theorem chainMini407k6v40_59 : ChainAt 407 421 44 6162 85773 6 6 40 43106 36876 43022 :=
  ChainAt.split (mid:=39949) (ChainAt.cons partMini407k6v40_60 (ChainAt.cons partMini407k6v40_61 (ChainAt.cons partMini407k6v40_62 (chainMini407k6v40_63)))) (ChainAt.cons partMini407k6v40_67 (ChainAt.cons partMini407k6v40_68 (ChainAt.cons partMini407k6v40_69 (chainMini407k6v40_70))))

private theorem partMini407k6v40_76 : entry 407 421 44 6162 85773 6 6 40 43106 41170 1 6 342559 43022 44558 = true := by
  decide +kernel

private theorem partMini407k6v40_77 : entry 407 421 44 6162 85773 6 6 40 41170 38221 2 6 329225 43022 44558 = true := by
  decide +kernel

private theorem partMini407k6v40_78 : entry 407 421 44 6162 85773 6 6 40 38221 33861 2 6 307612 43022 44558 = true := by
  decide +kernel

private theorem partMini407k6v40_79 : entry 407 421 44 6162 85773 6 6 40 33861 27258 2 6 271909 43022 44558 = true := by
  decide +kernel

private theorem partMini407k6v40_80 : entry 407 421 44 6162 85773 6 6 40 27258 18312 2 6 203126 43022 44558 = true := by
  decide +kernel

private theorem chainMini407k6v40_81 : ChainAt 407 421 44 6162 85773 6 6 40 18312 43022 44558 :=
  ChainAt.close (by decide +kernel : min 44558 (Maple.exteriorCost 18312) < 43022)

private theorem chainMini407k6v40_78 : ChainAt 407 421 44 6162 85773 6 6 40 38221 43022 44558 :=
  ChainAt.cons partMini407k6v40_78 (ChainAt.cons partMini407k6v40_79 (ChainAt.cons partMini407k6v40_80 (chainMini407k6v40_81)))

private theorem partMini407k6v40_82 : entry 407 421 44 6162 85773 6 6 40 43106 41173 2 6 339109 44558 46095 = true := by
  decide +kernel

private theorem partMini407k6v40_83 : entry 407 421 44 6162 85773 6 6 40 41173 38350 2 6 325557 44558 46095 = true := by
  decide +kernel

private theorem partMini407k6v40_84 : entry 407 421 44 6162 85773 6 6 40 38350 34151 2 6 304487 44558 46095 = true := by
  decide +kernel

private theorem partMini407k6v40_85 : entry 407 421 44 6162 85773 6 6 40 34151 27716 2 6 269485 44558 46095 = true := by
  decide +kernel

private theorem partMini407k6v40_86 : entry 407 421 44 6162 85773 6 6 40 27716 18945 2 6 201115 44558 46095 = true := by
  decide +kernel

private theorem chainMini407k6v40_87 : ChainAt 407 421 44 6162 85773 6 6 40 18945 44558 46095 :=
  ChainAt.close (by decide +kernel : min 46095 (Maple.exteriorCost 18945) < 44558)

private theorem chainMini407k6v40_84 : ChainAt 407 421 44 6162 85773 6 6 40 38350 44558 46095 :=
  ChainAt.cons partMini407k6v40_84 (ChainAt.cons partMini407k6v40_85 (ChainAt.cons partMini407k6v40_86 (chainMini407k6v40_87)))

private theorem chainMini407k6v40_75 : ChainAt 407 421 44 6162 85773 6 6 40 43106 43022 46095 :=
  ChainAt.split (mid:=44558) (ChainAt.cons partMini407k6v40_76 (ChainAt.cons partMini407k6v40_77 (chainMini407k6v40_78))) (ChainAt.cons partMini407k6v40_82 (ChainAt.cons partMini407k6v40_83 (chainMini407k6v40_84)))

private theorem partMini407k6v40_89 : entry 407 421 44 6162 85773 6 6 40 43106 41344 1 6 335578 46095 47631 = true := by
  decide +kernel

private theorem partMini407k6v40_90 : entry 407 421 44 6162 85773 6 6 40 41344 38788 2 6 323024 46095 47631 = true := by
  decide +kernel

private theorem partMini407k6v40_91 : entry 407 421 44 6162 85773 6 6 40 38788 34890 2 6 303717 46095 47631 = true := by
  decide +kernel

private theorem partMini407k6v40_92 : entry 407 421 44 6162 85773 6 6 40 34890 28830 2 6 271070 46095 47631 = true := by
  decide +kernel

private theorem partMini407k6v40_93 : entry 407 421 44 6162 85773 6 6 40 28830 20528 2 6 207513 46095 47631 = true := by
  decide +kernel

private theorem chainMini407k6v40_94 : ChainAt 407 421 44 6162 85773 6 6 40 20528 46095 47631 :=
  ChainAt.close (by decide +kernel : min 47631 (Maple.exteriorCost 20528) < 46095)

private theorem chainMini407k6v40_91 : ChainAt 407 421 44 6162 85773 6 6 40 38788 46095 47631 :=
  ChainAt.cons partMini407k6v40_91 (ChainAt.cons partMini407k6v40_92 (ChainAt.cons partMini407k6v40_93 (chainMini407k6v40_94)))

private theorem partMini407k6v40_95 : entry 407 421 44 6162 85773 6 6 40 43106 41321 1 6 331966 47631 49168 = true := by
  decide +kernel

private theorem partMini407k6v40_96 : entry 407 421 44 6162 85773 6 6 40 41321 38476 2 6 319001 47631 49168 = true := by
  decide +kernel

private theorem partMini407k6v40_97 : entry 407 421 44 6162 85773 6 6 40 38476 34236 2 6 296932 47631 49168 = true := by
  decide +kernel

private theorem partMini407k6v40_98 : entry 407 421 44 6162 85773 6 6 40 34236 27860 2 6 259776 47631 49168 = true := by
  decide +kernel

private theorem partMini407k6v40_99 : entry 407 421 44 6162 85773 6 6 40 27860 19137 2 7 185950 47631 49168 = true := by
  decide +kernel

private theorem chainMini407k6v40_100 : ChainAt 407 421 44 6162 85773 6 6 40 19137 47631 49168 :=
  ChainAt.close (by decide +kernel : min 49168 (Maple.exteriorCost 19137) < 47631)

private theorem chainMini407k6v40_97 : ChainAt 407 421 44 6162 85773 6 6 40 38476 47631 49168 :=
  ChainAt.cons partMini407k6v40_97 (ChainAt.cons partMini407k6v40_98 (ChainAt.cons partMini407k6v40_99 (chainMini407k6v40_100)))

private theorem chainMini407k6v40_88 : ChainAt 407 421 44 6162 85773 6 6 40 43106 46095 49168 :=
  ChainAt.split (mid:=47631) (ChainAt.cons partMini407k6v40_89 (ChainAt.cons partMini407k6v40_90 (chainMini407k6v40_91))) (ChainAt.cons partMini407k6v40_95 (ChainAt.cons partMini407k6v40_96 (chainMini407k6v40_97)))

private theorem chainMini407k6v40_74 : ChainAt 407 421 44 6162 85773 6 6 40 43106 43022 49168 :=
  ChainAt.split (mid:=46095) (chainMini407k6v40_75) (chainMini407k6v40_88)

private theorem chainMini407k6v40_58 : ChainAt 407 421 44 6162 85773 6 6 40 43106 36876 49168 :=
  ChainAt.split (mid:=43022) (chainMini407k6v40_59) (chainMini407k6v40_74)

private theorem chainMini407k6v40_35 : ChainAt 407 421 44 6162 85773 6 6 40 43106 24584 49168 :=
  ChainAt.split (mid:=36876) (ChainAt.cons partMini407k6v40_36 (chainMini407k6v40_37)) (chainMini407k6v40_58)

private theorem chainMini407k6v40_6 : ChainAt 407 421 44 6162 85773 6 6 40 43106 0 49168 :=
  ChainAt.split (mid:=24584) (ChainAt.cons partMini407k6v40_7 (chainMini407k6v40_8)) (chainMini407k6v40_35)

private theorem partMini407k6v40_101 : entry 407 421 44 6162 85773 6 6 40 46750 44268 1 5 353466 49168 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_104 : entry 407 421 44 6162 85773 6 6 40 44268 42145 1 6 336543 49168 60087 = true := by
  decide +kernel

private theorem partMini407k6v40_107 : entry 407 421 44 6162 85773 6 6 40 42145 40093 2 6 321226 49168 51897 = true := by
  decide +kernel

private theorem partMini407k6v40_108 : entry 407 421 44 6162 85773 6 6 40 40093 37092 2 6 305545 49168 51897 = true := by
  decide +kernel

private theorem partMini407k6v40_109 : entry 407 421 44 6162 85773 6 6 40 37092 32328 2 6 280687 49168 51897 = true := by
  decide +kernel

private theorem partMini407k6v40_110 : entry 407 421 44 6162 85773 6 6 40 32328 25588 2 6 234407 49168 51897 = true := by
  decide +kernel

private theorem partMini407k6v40_111 : entry 407 421 44 6162 85773 6 6 40 25588 16118 2 7 131878 49168 51897 = true := by
  decide +kernel

private theorem chainMini407k6v40_112 : ChainAt 407 421 44 6162 85773 6 6 40 16118 49168 51897 :=
  ChainAt.close (by decide +kernel : min 51897 (Maple.exteriorCost 16118) < 49168)

private theorem chainMini407k6v40_109 : ChainAt 407 421 44 6162 85773 6 6 40 37092 49168 51897 :=
  ChainAt.cons partMini407k6v40_109 (ChainAt.cons partMini407k6v40_110 (ChainAt.cons partMini407k6v40_111 (chainMini407k6v40_112)))

private theorem partMini407k6v40_113 : entry 407 421 44 6162 85773 6 6 40 42145 40314 2 6 314165 51897 54627 = true := by
  decide +kernel

private theorem partMini407k6v40_114 : entry 407 421 44 6162 85773 6 6 40 40314 37249 2 6 299663 51897 54627 = true := by
  decide +kernel

private theorem partMini407k6v40_115 : entry 407 421 44 6162 85773 6 6 40 37249 32712 2 6 273247 51897 54627 = true := by
  decide +kernel

private theorem partMini407k6v40_116 : entry 407 421 44 6162 85773 6 6 40 32712 26077 2 6 226872 51897 54627 = true := by
  decide +kernel

private theorem partMini407k6v40_117 : entry 407 421 44 6162 85773 6 6 40 26077 16228 2 7 111031 51897 54627 = true := by
  decide +kernel

private theorem chainMini407k6v40_118 : ChainAt 407 421 44 6162 85773 6 6 40 16228 51897 54627 :=
  ChainAt.close (by decide +kernel : min 54627 (Maple.exteriorCost 16228) < 51897)

private theorem chainMini407k6v40_115 : ChainAt 407 421 44 6162 85773 6 6 40 37249 51897 54627 :=
  ChainAt.cons partMini407k6v40_115 (ChainAt.cons partMini407k6v40_116 (ChainAt.cons partMini407k6v40_117 (chainMini407k6v40_118)))

private theorem chainMini407k6v40_106 : ChainAt 407 421 44 6162 85773 6 6 40 42145 49168 54627 :=
  ChainAt.split (mid:=51897) (ChainAt.cons partMini407k6v40_107 (ChainAt.cons partMini407k6v40_108 (chainMini407k6v40_109))) (ChainAt.cons partMini407k6v40_113 (ChainAt.cons partMini407k6v40_114 (chainMini407k6v40_115)))

private theorem partMini407k6v40_120 : entry 407 421 44 6162 85773 6 6 40 42145 40279 2 6 306747 54627 57357 = true := by
  decide +kernel

private theorem partMini407k6v40_121 : entry 407 421 44 6162 85773 6 6 40 40279 37183 2 6 291320 54627 57357 = true := by
  decide +kernel

private theorem partMini407k6v40_122 : entry 407 421 44 6162 85773 6 6 40 37183 32686 2 6 263191 54627 57357 = true := by
  decide +kernel

private theorem partMini407k6v40_123 : entry 407 421 44 6162 85773 6 6 40 32686 25857 2 6 213570 54627 57357 = true := by
  decide +kernel

private theorem chainMini407k6v40_124 : ChainAt 407 421 44 6162 85773 6 6 40 25857 54627 57357 :=
  ChainAt.close (by decide +kernel : min 57357 (Maple.exteriorCost 25857) < 54627)

private theorem chainMini407k6v40_122 : ChainAt 407 421 44 6162 85773 6 6 40 37183 54627 57357 :=
  ChainAt.cons partMini407k6v40_122 (ChainAt.cons partMini407k6v40_123 (chainMini407k6v40_124))

private theorem partMini407k6v40_125 : entry 407 421 44 6162 85773 6 6 40 42145 40116 2 6 298930 57357 60087 = true := by
  decide +kernel

private theorem partMini407k6v40_126 : entry 407 421 44 6162 85773 6 6 40 40116 36840 2 6 281307 57357 60087 = true := by
  decide +kernel

private theorem partMini407k6v40_127 : entry 407 421 44 6162 85773 6 6 40 36840 31838 2 6 249425 57357 60087 = true := by
  decide +kernel

private theorem partMini407k6v40_128 : entry 407 421 44 6162 85773 6 6 40 31838 24530 2 7 186063 57357 60087 = true := by
  decide +kernel

private theorem chainMini407k6v40_129 : ChainAt 407 421 44 6162 85773 6 6 40 24530 57357 60087 :=
  ChainAt.close (by decide +kernel : min 60087 (Maple.exteriorCost 24530) < 57357)

private theorem chainMini407k6v40_127 : ChainAt 407 421 44 6162 85773 6 6 40 36840 57357 60087 :=
  ChainAt.cons partMini407k6v40_127 (ChainAt.cons partMini407k6v40_128 (chainMini407k6v40_129))

private theorem chainMini407k6v40_119 : ChainAt 407 421 44 6162 85773 6 6 40 42145 54627 60087 :=
  ChainAt.split (mid:=57357) (ChainAt.cons partMini407k6v40_120 (ChainAt.cons partMini407k6v40_121 (chainMini407k6v40_122))) (ChainAt.cons partMini407k6v40_125 (ChainAt.cons partMini407k6v40_126 (chainMini407k6v40_127)))

private theorem chainMini407k6v40_105 : ChainAt 407 421 44 6162 85773 6 6 40 42145 49168 60087 :=
  ChainAt.split (mid:=54627) (chainMini407k6v40_106) (chainMini407k6v40_119)

private theorem partMini407k6v40_130 : entry 407 421 44 6162 85773 6 6 40 44268 42261 1 6 308572 60087 71007 = true := by
  decide +kernel

private theorem partMini407k6v40_133 : entry 407 421 44 6162 85773 6 6 40 42261 40148 2 6 291674 60087 62817 = true := by
  decide +kernel

private theorem partMini407k6v40_134 : entry 407 421 44 6162 85773 6 6 40 40148 36704 2 6 272417 60087 62817 = true := by
  decide +kernel

private theorem partMini407k6v40_135 : entry 407 421 44 6162 85773 6 6 40 36704 31461 2 6 236520 60087 62817 = true := by
  decide +kernel

private theorem partMini407k6v40_136 : entry 407 421 44 6162 85773 6 6 40 31461 23813 2 7 158923 60087 62817 = true := by
  decide +kernel

private theorem chainMini407k6v40_137 : ChainAt 407 421 44 6162 85773 6 6 40 23813 60087 62817 :=
  ChainAt.close (by decide +kernel : min 62817 (Maple.exteriorCost 23813) < 60087)

private theorem chainMini407k6v40_135 : ChainAt 407 421 44 6162 85773 6 6 40 36704 60087 62817 :=
  ChainAt.cons partMini407k6v40_135 (ChainAt.cons partMini407k6v40_136 (chainMini407k6v40_137))

private theorem partMini407k6v40_138 : entry 407 421 44 6162 85773 6 6 40 42261 40143 2 6 282932 62817 65547 = true := by
  decide +kernel

private theorem partMini407k6v40_139 : entry 407 421 44 6162 85773 6 6 40 40143 36415 2 6 262508 62817 65547 = true := by
  decide +kernel

private theorem partMini407k6v40_140 : entry 407 421 44 6162 85773 6 6 40 36415 30730 2 6 220146 62817 65547 = true := by
  decide +kernel

private theorem partMini407k6v40_141 : entry 407 421 44 6162 85773 6 6 40 30730 21632 2 7 100417 62817 65547 = true := by
  decide +kernel

private theorem chainMini407k6v40_142 : ChainAt 407 421 44 6162 85773 6 6 40 21632 62817 65547 :=
  ChainAt.close (by decide +kernel : min 65547 (Maple.exteriorCost 21632) < 62817)

private theorem chainMini407k6v40_140 : ChainAt 407 421 44 6162 85773 6 6 40 36415 62817 65547 :=
  ChainAt.cons partMini407k6v40_140 (ChainAt.cons partMini407k6v40_141 (chainMini407k6v40_142))

private theorem chainMini407k6v40_132 : ChainAt 407 421 44 6162 85773 6 6 40 42261 60087 65547 :=
  ChainAt.split (mid:=62817) (ChainAt.cons partMini407k6v40_133 (ChainAt.cons partMini407k6v40_134 (chainMini407k6v40_135))) (ChainAt.cons partMini407k6v40_138 (ChainAt.cons partMini407k6v40_139 (chainMini407k6v40_140)))

private theorem partMini407k6v40_144 : entry 407 421 44 6162 85773 6 6 40 42261 39860 2 6 273587 65547 68277 = true := by
  decide +kernel

private theorem partMini407k6v40_145 : entry 407 421 44 6162 85773 6 6 40 39860 35870 2 6 248720 65547 68277 = true := by
  decide +kernel

private theorem partMini407k6v40_146 : entry 407 421 44 6162 85773 6 6 40 35870 29863 2 6 197208 65547 68277 = true := by
  decide +kernel

private theorem chainMini407k6v40_147 : ChainAt 407 421 44 6162 85773 6 6 40 29863 65547 68277 :=
  ChainAt.close (by decide +kernel : min 68277 (Maple.exteriorCost 29863) < 65547)

private theorem chainMini407k6v40_146 : ChainAt 407 421 44 6162 85773 6 6 40 35870 65547 68277 :=
  ChainAt.cons partMini407k6v40_146 (chainMini407k6v40_147)

private theorem partMini407k6v40_148 : entry 407 421 44 6162 85773 6 6 40 42261 39524 2 6 263525 68277 71007 = true := by
  decide +kernel

private theorem partMini407k6v40_149 : entry 407 421 44 6162 85773 6 6 40 39524 35006 2 6 232653 68277 71007 = true := by
  decide +kernel

private theorem partMini407k6v40_150 : entry 407 421 44 6162 85773 6 6 40 35006 28233 2 7 160954 68277 71007 = true := by
  decide +kernel

private theorem chainMini407k6v40_151 : ChainAt 407 421 44 6162 85773 6 6 40 28233 68277 71007 :=
  ChainAt.close (by decide +kernel : min 71007 (Maple.exteriorCost 28233) < 68277)

private theorem chainMini407k6v40_150 : ChainAt 407 421 44 6162 85773 6 6 40 35006 68277 71007 :=
  ChainAt.cons partMini407k6v40_150 (chainMini407k6v40_151)

private theorem chainMini407k6v40_143 : ChainAt 407 421 44 6162 85773 6 6 40 42261 65547 71007 :=
  ChainAt.split (mid:=68277) (ChainAt.cons partMini407k6v40_144 (ChainAt.cons partMini407k6v40_145 (chainMini407k6v40_146))) (ChainAt.cons partMini407k6v40_148 (ChainAt.cons partMini407k6v40_149 (chainMini407k6v40_150)))

private theorem chainMini407k6v40_131 : ChainAt 407 421 44 6162 85773 6 6 40 42261 60087 71007 :=
  ChainAt.split (mid:=65547) (chainMini407k6v40_132) (chainMini407k6v40_143)

private theorem chainMini407k6v40_103 : ChainAt 407 421 44 6162 85773 6 6 40 44268 49168 71007 :=
  ChainAt.split (mid:=60087) (ChainAt.cons partMini407k6v40_104 (chainMini407k6v40_105)) (ChainAt.cons partMini407k6v40_130 (chainMini407k6v40_131))

private theorem partMini407k6v40_152 : entry 407 421 44 6162 85773 6 6 40 44268 42050 1 6 273757 71007 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_155 : entry 407 421 44 6162 85773 6 6 40 42050 39284 2 6 250222 71007 75247 = true := by
  decide +kernel

private theorem partMini407k6v40_156 : entry 407 421 44 6162 85773 6 6 40 39284 34996 2 6 215507 71007 75247 = true := by
  decide +kernel

private theorem partMini407k6v40_157 : entry 407 421 44 6162 85773 6 6 40 34996 27621 2 7 128389 71007 75247 = true := by
  decide +kernel

private theorem chainMini407k6v40_158 : ChainAt 407 421 44 6162 85773 6 6 40 27621 71007 75247 :=
  ChainAt.close (by decide +kernel : min 75247 (Maple.exteriorCost 27621) < 71007)

private theorem partMini407k6v40_159 : entry 407 421 44 6162 85773 6 6 40 42050 38857 2 6 230614 75247 79488 = true := by
  decide +kernel

private theorem partMini407k6v40_160 : entry 407 421 44 6162 85773 6 6 40 38857 33792 2 7 180685 75247 79488 = true := by
  decide +kernel

private theorem chainMini407k6v40_161 : ChainAt 407 421 44 6162 85773 6 6 40 33792 75247 79488 :=
  ChainAt.close (by decide +kernel : min 79488 (Maple.exteriorCost 33792) < 75247)

private theorem chainMini407k6v40_154 : ChainAt 407 421 44 6162 85773 6 6 40 42050 71007 79488 :=
  ChainAt.split (mid:=75247) (ChainAt.cons partMini407k6v40_155 (ChainAt.cons partMini407k6v40_156 (ChainAt.cons partMini407k6v40_157 (chainMini407k6v40_158)))) (ChainAt.cons partMini407k6v40_159 (ChainAt.cons partMini407k6v40_160 (chainMini407k6v40_161)))

private theorem partMini407k6v40_162 : entry 407 421 44 6162 85773 6 6 40 42050 39417 2 7 206657 79488 1000000 = true := by
  decide +kernel

private theorem partMini407k6v40_163 : entry 407 421 44 6162 85773 6 6 40 39417 33473 2 7 152772 79488 1000000 = true := by
  decide +kernel

private theorem chainMini407k6v40_164 : ChainAt 407 421 44 6162 85773 6 6 40 33473 79488 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33473) < 79488)

private theorem chainMini407k6v40_153 : ChainAt 407 421 44 6162 85773 6 6 40 42050 71007 1000000 :=
  ChainAt.split (mid:=79488) (chainMini407k6v40_154) (ChainAt.cons partMini407k6v40_162 (ChainAt.cons partMini407k6v40_163 (chainMini407k6v40_164)))

private theorem chainMini407k6v40_102 : ChainAt 407 421 44 6162 85773 6 6 40 44268 49168 1000000 :=
  ChainAt.split (mid:=71007) (chainMini407k6v40_103) (ChainAt.cons partMini407k6v40_152 (chainMini407k6v40_153))

private theorem chainMini407k6v40_4 : ChainAt 407 421 44 6162 85773 6 6 40 46750 0 1000000 :=
  ChainAt.split (mid:=49168) (ChainAt.cons partMini407k6v40_5 (chainMini407k6v40_6)) (ChainAt.cons partMini407k6v40_101 (chainMini407k6v40_102))

theorem coverMini407k6v40 : Covers 407 421 44 6162 85773 6 6 40 :=
  ChainAt.cons partMini407k6v40_0 (ChainAt.cons partMini407k6v40_1 (ChainAt.cons partMini407k6v40_2 (ChainAt.cons partMini407k6v40_3 (chainMini407k6v40_4))))


private theorem gainMini407k6v40 : WorstPoint.Gram.checkGain false 6 4831 407 15 = true := by
  decide +kernel

private theorem tollMini407k6v40 : PairRay.CrestPrime.toll 407 421 6 421 ≤ 6162*407 := by
  decide +kernel

theorem rangeMini407k6v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 421)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=421) (k:=6) (H:=6) (p:=6162) (L:=85773) (m:=44) (v:=40) (P:=4831)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k6v40 (by decide) gainMini407k6v40
    (by decide) (by decide) coverMini407k6v40

end Conjectures.Erdos272.ShortBound.Glen
