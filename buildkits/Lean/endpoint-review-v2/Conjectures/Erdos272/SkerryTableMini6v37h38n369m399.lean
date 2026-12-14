module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 37 and 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v37h38n369m399_0 : entry 369 399 38 6735 86082 6 6 37 254000 103528 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_1 : entry 369 399 38 6735 86082 6 6 37 103528 58415 1 3 646850 0 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_2 : entry 369 399 38 6735 86082 6 6 37 58415 47392 1 5 486718 0 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_3 : entry 369 399 38 6735 86082 6 6 37 47392 44637 1 5 438729 0 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_5 : entry 369 399 38 6735 86082 6 6 37 44637 41297 1 5 425884 0 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_7 : entry 369 399 38 6735 86082 6 6 37 41297 39012 1 6 409768 0 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_10 : entry 369 399 38 6735 86082 6 6 37 39012 37005 1 6 398364 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_11 : entry 369 399 38 6735 86082 6 6 37 37005 34175 2 6 388068 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_12 : entry 369 399 38 6735 86082 6 6 37 34175 30297 2 6 373064 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_13 : entry 369 399 38 6735 86082 6 6 37 30297 24495 2 7 351455 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_14 : entry 369 399 38 6735 86082 6 6 37 24495 14795 2 7 316352 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_15 : entry 369 399 38 6735 86082 6 6 37 14795 75 2 7 246604 0 5853 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_16 : entry 369 399 38 6735 86082 6 6 37 75 0 2 7 20655 0 5853 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_13 : ChainAt 369 399 38 6735 86082 6 6 37 30297 0 5853 :=
  ChainAt.cons partMini6v37h38n369m399_13 (ChainAt.cons partMini6v37h38n369m399_14 (ChainAt.cons partMini6v37h38n369m399_15 (ChainAt.endAt partMini6v37h38n369m399_16)))

private theorem partMini6v37h38n369m399_18 : entry 369 399 38 6735 86082 6 6 37 39012 36418 2 6 389156 5853 8780 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_19 : entry 369 399 38 6735 86082 6 6 37 36418 32825 2 6 375248 5853 8780 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_20 : entry 369 399 38 6735 86082 6 6 37 32825 27481 2 6 355061 5853 8780 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_21 : entry 369 399 38 6735 86082 6 6 37 27481 19144 2 7 322640 5853 8780 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_22 : entry 369 399 38 6735 86082 6 6 37 19144 6428 2 7 263951 5853 8780 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_23 : entry 369 399 38 6735 86082 6 6 37 6428 0 2 7 127679 5853 8780 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_20 : ChainAt 369 399 38 6735 86082 6 6 37 32825 5853 8780 :=
  ChainAt.cons partMini6v37h38n369m399_20 (ChainAt.cons partMini6v37h38n369m399_21 (ChainAt.cons partMini6v37h38n369m399_22 (ChainAt.endAt partMini6v37h38n369m399_23)))

private theorem partMini6v37h38n369m399_24 : entry 369 399 38 6735 86082 6 6 37 39012 36870 2 6 384358 8780 11707 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_25 : entry 369 399 38 6735 86082 6 6 37 36870 33828 2 6 372666 8780 11707 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_26 : entry 369 399 38 6735 86082 6 6 37 33828 29064 2 6 355377 8780 11707 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_27 : entry 369 399 38 6735 86082 6 6 37 29064 21806 2 7 326396 8780 11707 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_28 : entry 369 399 38 6735 86082 6 6 37 21806 10655 2 7 276200 8780 11707 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_29 : entry 369 399 38 6735 86082 6 6 37 10655 0 2 7 170661 8780 11707 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_26 : ChainAt 369 399 38 6735 86082 6 6 37 33828 8780 11707 :=
  ChainAt.cons partMini6v37h38n369m399_26 (ChainAt.cons partMini6v37h38n369m399_27 (ChainAt.cons partMini6v37h38n369m399_28 (ChainAt.endAt partMini6v37h38n369m399_29)))

private theorem chainMini6v37h38n369m399_17 : ChainAt 369 399 38 6735 86082 6 6 37 39012 5853 11707 :=
  ChainAt.split (mid:=8780) (ChainAt.cons partMini6v37h38n369m399_18 (ChainAt.cons partMini6v37h38n369m399_19 (chainMini6v37h38n369m399_20))) (ChainAt.cons partMini6v37h38n369m399_24 (ChainAt.cons partMini6v37h38n369m399_25 (chainMini6v37h38n369m399_26)))

private theorem chainMini6v37h38n369m399_9 : ChainAt 369 399 38 6735 86082 6 6 37 39012 0 11707 :=
  ChainAt.split (mid:=5853) (ChainAt.cons partMini6v37h38n369m399_10 (ChainAt.cons partMini6v37h38n369m399_11 (ChainAt.cons partMini6v37h38n369m399_12 (chainMini6v37h38n369m399_13)))) (chainMini6v37h38n369m399_17)

private theorem partMini6v37h38n369m399_32 : entry 369 399 38 6735 86082 6 6 37 39012 36768 2 6 379419 11707 14634 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_33 : entry 369 399 38 6735 86082 6 6 37 36768 33619 2 6 366887 11707 14634 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_34 : entry 369 399 38 6735 86082 6 6 37 33619 28750 2 6 348507 11707 14634 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_35 : entry 369 399 38 6735 86082 6 6 37 28750 21796 2 6 317900 11707 14634 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_36 : entry 369 399 38 6735 86082 6 6 37 21796 10898 2 7 267840 11707 14634 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_37 : entry 369 399 38 6735 86082 6 6 37 10898 0 2 7 157572 11707 14634 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_34 : ChainAt 369 399 38 6735 86082 6 6 37 33619 11707 14634 :=
  ChainAt.cons partMini6v37h38n369m399_34 (ChainAt.cons partMini6v37h38n369m399_35 (ChainAt.cons partMini6v37h38n369m399_36 (ChainAt.endAt partMini6v37h38n369m399_37)))

private theorem partMini6v37h38n369m399_38 : entry 369 399 38 6735 86082 6 6 37 39012 37369 2 6 374331 14634 17561 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_39 : entry 369 399 38 6735 86082 6 6 37 37369 34918 2 6 364987 14634 17561 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_40 : entry 369 399 38 6735 86082 6 6 37 34918 31390 2 6 350562 14634 17561 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_41 : entry 369 399 38 6735 86082 6 6 37 31390 26089 2 6 328623 14634 17561 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_42 : entry 369 399 38 6735 86082 6 6 37 26089 17678 2 7 292381 14634 17561 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_43 : entry 369 399 38 6735 86082 6 6 37 17678 5738 2 7 222072 14634 17561 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_44 : ChainAt 369 399 38 6735 86082 6 6 37 5738 14634 17561 :=
  ChainAt.close (by decide +kernel : min 17561 (Maple.exteriorCost 5738) < 14634)

private theorem chainMini6v37h38n369m399_40 : ChainAt 369 399 38 6735 86082 6 6 37 34918 14634 17561 :=
  ChainAt.cons partMini6v37h38n369m399_40 (ChainAt.cons partMini6v37h38n369m399_41 (ChainAt.cons partMini6v37h38n369m399_42 (ChainAt.cons partMini6v37h38n369m399_43 (chainMini6v37h38n369m399_44))))

private theorem chainMini6v37h38n369m399_31 : ChainAt 369 399 38 6735 86082 6 6 37 39012 11707 17561 :=
  ChainAt.split (mid:=14634) (ChainAt.cons partMini6v37h38n369m399_32 (ChainAt.cons partMini6v37h38n369m399_33 (chainMini6v37h38n369m399_34))) (ChainAt.cons partMini6v37h38n369m399_38 (ChainAt.cons partMini6v37h38n369m399_39 (chainMini6v37h38n369m399_40)))

private theorem partMini6v37h38n369m399_46 : entry 369 399 38 6735 86082 6 6 37 39012 37265 2 6 369083 17561 20488 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_47 : entry 369 399 38 6735 86082 6 6 37 37265 34706 2 6 358899 17561 20488 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_48 : entry 369 399 38 6735 86082 6 6 37 34706 31058 2 6 343402 17561 20488 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_49 : entry 369 399 38 6735 86082 6 6 37 31058 25574 2 6 319925 17561 20488 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_50 : entry 369 399 38 6735 86082 6 6 37 25574 17115 2 7 280669 17561 20488 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_51 : entry 369 399 38 6735 86082 6 6 37 17115 5388 2 7 204325 17561 20488 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_52 : ChainAt 369 399 38 6735 86082 6 6 37 5388 17561 20488 :=
  ChainAt.close (by decide +kernel : min 20488 (Maple.exteriorCost 5388) < 17561)

private theorem chainMini6v37h38n369m399_48 : ChainAt 369 399 38 6735 86082 6 6 37 34706 17561 20488 :=
  ChainAt.cons partMini6v37h38n369m399_48 (ChainAt.cons partMini6v37h38n369m399_49 (ChainAt.cons partMini6v37h38n369m399_50 (ChainAt.cons partMini6v37h38n369m399_51 (chainMini6v37h38n369m399_52))))

private theorem partMini6v37h38n369m399_53 : entry 369 399 38 6735 86082 6 6 37 39012 37649 2 6 363663 20488 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_54 : entry 369 399 38 6735 86082 6 6 37 37649 35528 2 6 355545 20488 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_55 : entry 369 399 38 6735 86082 6 6 37 35528 32416 2 6 342501 20488 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_56 : entry 369 399 38 6735 86082 6 6 37 32416 27658 2 6 322332 20488 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_57 : entry 369 399 38 6735 86082 6 6 37 27658 20357 2 7 288541 20488 23415 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_58 : entry 369 399 38 6735 86082 6 6 37 20357 9881 2 7 225990 20488 23415 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_59 : ChainAt 369 399 38 6735 86082 6 6 37 9881 20488 23415 :=
  ChainAt.close (by decide +kernel : min 23415 (Maple.exteriorCost 9881) < 20488)

private theorem chainMini6v37h38n369m399_55 : ChainAt 369 399 38 6735 86082 6 6 37 35528 20488 23415 :=
  ChainAt.cons partMini6v37h38n369m399_55 (ChainAt.cons partMini6v37h38n369m399_56 (ChainAt.cons partMini6v37h38n369m399_57 (ChainAt.cons partMini6v37h38n369m399_58 (chainMini6v37h38n369m399_59))))

private theorem chainMini6v37h38n369m399_45 : ChainAt 369 399 38 6735 86082 6 6 37 39012 17561 23415 :=
  ChainAt.split (mid:=20488) (ChainAt.cons partMini6v37h38n369m399_46 (ChainAt.cons partMini6v37h38n369m399_47 (chainMini6v37h38n369m399_48))) (ChainAt.cons partMini6v37h38n369m399_53 (ChainAt.cons partMini6v37h38n369m399_54 (chainMini6v37h38n369m399_55)))

private theorem chainMini6v37h38n369m399_30 : ChainAt 369 399 38 6735 86082 6 6 37 39012 11707 23415 :=
  ChainAt.split (mid:=17561) (chainMini6v37h38n369m399_31) (chainMini6v37h38n369m399_45)

private theorem chainMini6v37h38n369m399_8 : ChainAt 369 399 38 6735 86082 6 6 37 39012 0 23415 :=
  ChainAt.split (mid:=11707) (chainMini6v37h38n369m399_9) (chainMini6v37h38n369m399_30)

private theorem partMini6v37h38n369m399_61 : entry 369 399 38 6735 86082 6 6 37 41297 39422 1 5 371577 23415 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_64 : entry 369 399 38 6735 86082 6 6 37 39422 38324 1 6 360525 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_65 : entry 369 399 38 6735 86082 6 6 37 38324 36752 2 6 353880 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_66 : entry 369 399 38 6735 86082 6 6 37 36752 34381 2 6 344124 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_67 : entry 369 399 38 6735 86082 6 6 37 34381 30933 2 6 328813 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_68 : entry 369 399 38 6735 86082 6 6 37 30933 25262 2 6 305048 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_69 : entry 369 399 38 6735 86082 6 6 37 25262 16853 2 6 260771 23415 26341 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_70 : entry 369 399 38 6735 86082 6 6 37 16853 5512 2 7 172112 23415 26341 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_71 : ChainAt 369 399 38 6735 86082 6 6 37 5512 23415 26341 :=
  ChainAt.close (by decide +kernel : min 26341 (Maple.exteriorCost 5512) < 23415)

private theorem chainMini6v37h38n369m399_66 : ChainAt 369 399 38 6735 86082 6 6 37 36752 23415 26341 :=
  ChainAt.cons partMini6v37h38n369m399_66 (ChainAt.cons partMini6v37h38n369m399_67 (ChainAt.cons partMini6v37h38n369m399_68 (ChainAt.cons partMini6v37h38n369m399_69 (ChainAt.cons partMini6v37h38n369m399_70 (chainMini6v37h38n369m399_71)))))

private theorem partMini6v37h38n369m399_72 : entry 369 399 38 6735 86082 6 6 37 39422 38464 1 6 354791 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_73 : entry 369 399 38 6735 86082 6 6 37 38464 36798 2 6 348843 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_74 : entry 369 399 38 6735 86082 6 6 37 36798 34307 2 6 338227 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_75 : entry 369 399 38 6735 86082 6 6 37 34307 30661 2 6 321634 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_76 : entry 369 399 38 6735 86082 6 6 37 30661 25136 2 6 295487 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_77 : entry 369 399 38 6735 86082 6 6 37 25136 16692 2 6 250029 26341 29268 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_78 : entry 369 399 38 6735 86082 6 6 37 16692 5415 2 7 151248 26341 29268 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_79 : ChainAt 369 399 38 6735 86082 6 6 37 5415 26341 29268 :=
  ChainAt.close (by decide +kernel : min 29268 (Maple.exteriorCost 5415) < 26341)

private theorem chainMini6v37h38n369m399_74 : ChainAt 369 399 38 6735 86082 6 6 37 36798 26341 29268 :=
  ChainAt.cons partMini6v37h38n369m399_74 (ChainAt.cons partMini6v37h38n369m399_75 (ChainAt.cons partMini6v37h38n369m399_76 (ChainAt.cons partMini6v37h38n369m399_77 (ChainAt.cons partMini6v37h38n369m399_78 (chainMini6v37h38n369m399_79)))))

private theorem chainMini6v37h38n369m399_63 : ChainAt 369 399 38 6735 86082 6 6 37 39422 23415 29268 :=
  ChainAt.split (mid:=26341) (ChainAt.cons partMini6v37h38n369m399_64 (ChainAt.cons partMini6v37h38n369m399_65 (chainMini6v37h38n369m399_66))) (ChainAt.cons partMini6v37h38n369m399_72 (ChainAt.cons partMini6v37h38n369m399_73 (chainMini6v37h38n369m399_74)))

private theorem partMini6v37h38n369m399_81 : entry 369 399 38 6735 86082 6 6 37 39422 38415 2 6 348844 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_82 : entry 369 399 38 6735 86082 6 6 37 38415 37118 2 6 342410 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_83 : entry 369 399 38 6735 86082 6 6 37 37118 35054 2 6 333921 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_84 : entry 369 399 38 6735 86082 6 6 37 35054 31937 2 6 319894 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_85 : entry 369 399 38 6735 86082 6 6 37 31937 27115 2 6 297307 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_86 : entry 369 399 38 6735 86082 6 6 37 27115 19692 2 6 257948 29268 32195 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_87 : entry 369 399 38 6735 86082 6 6 37 19692 9533 2 7 177822 29268 32195 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_88 : ChainAt 369 399 38 6735 86082 6 6 37 9533 29268 32195 :=
  ChainAt.close (by decide +kernel : min 32195 (Maple.exteriorCost 9533) < 29268)

private theorem chainMini6v37h38n369m399_83 : ChainAt 369 399 38 6735 86082 6 6 37 37118 29268 32195 :=
  ChainAt.cons partMini6v37h38n369m399_83 (ChainAt.cons partMini6v37h38n369m399_84 (ChainAt.cons partMini6v37h38n369m399_85 (ChainAt.cons partMini6v37h38n369m399_86 (ChainAt.cons partMini6v37h38n369m399_87 (chainMini6v37h38n369m399_88)))))

private theorem partMini6v37h38n369m399_89 : entry 369 399 38 6735 86082 6 6 37 39422 38840 1 6 342669 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_90 : entry 369 399 38 6735 86082 6 6 37 38840 38115 2 6 338855 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_91 : entry 369 399 38 6735 86082 6 6 37 38115 36798 2 6 334037 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_92 : entry 369 399 38 6735 86082 6 6 37 36798 34720 2 6 325078 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_93 : entry 369 399 38 6735 86082 6 6 37 34720 31573 2 6 310350 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_94 : entry 369 399 38 6735 86082 6 6 37 31573 26654 2 6 286405 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_95 : entry 369 399 38 6735 86082 6 6 37 26654 19261 2 6 243526 32195 35122 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_96 : entry 369 399 38 6735 86082 6 6 37 19261 8892 2 6 152536 32195 35122 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_97 : ChainAt 369 399 38 6735 86082 6 6 37 8892 32195 35122 :=
  ChainAt.close (by decide +kernel : min 35122 (Maple.exteriorCost 8892) < 32195)

private theorem chainMini6v37h38n369m399_91 : ChainAt 369 399 38 6735 86082 6 6 37 38115 32195 35122 :=
  ChainAt.cons partMini6v37h38n369m399_91 (ChainAt.cons partMini6v37h38n369m399_92 (ChainAt.cons partMini6v37h38n369m399_93 (ChainAt.cons partMini6v37h38n369m399_94 (ChainAt.cons partMini6v37h38n369m399_95 (ChainAt.cons partMini6v37h38n369m399_96 (chainMini6v37h38n369m399_97))))))

private theorem chainMini6v37h38n369m399_80 : ChainAt 369 399 38 6735 86082 6 6 37 39422 29268 35122 :=
  ChainAt.split (mid:=32195) (ChainAt.cons partMini6v37h38n369m399_81 (ChainAt.cons partMini6v37h38n369m399_82 (chainMini6v37h38n369m399_83))) (ChainAt.cons partMini6v37h38n369m399_89 (ChainAt.cons partMini6v37h38n369m399_90 (chainMini6v37h38n369m399_91)))

private theorem chainMini6v37h38n369m399_62 : ChainAt 369 399 38 6735 86082 6 6 37 39422 23415 35122 :=
  ChainAt.split (mid:=29268) (chainMini6v37h38n369m399_63) (chainMini6v37h38n369m399_80)

private theorem partMini6v37h38n369m399_99 : entry 369 399 38 6735 86082 6 6 37 41297 39476 1 5 348582 35122 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_101 : entry 369 399 38 6735 86082 6 6 37 39476 38818 2 6 336607 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_102 : entry 369 399 38 6735 86082 6 6 37 38818 37919 2 6 332160 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_103 : entry 369 399 38 6735 86082 6 6 37 37919 36350 2 6 325973 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_104 : entry 369 399 38 6735 86082 6 6 37 36350 33954 2 6 314843 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_105 : entry 369 399 38 6735 86082 6 6 37 33954 30353 2 6 296924 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_106 : entry 369 399 38 6735 86082 6 6 37 30353 24611 2 6 267370 35122 38049 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_107 : entry 369 399 38 6735 86082 6 6 37 24611 16377 2 6 210019 35122 38049 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_108 : ChainAt 369 399 38 6735 86082 6 6 37 16377 35122 38049 :=
  ChainAt.close (by decide +kernel : min 38049 (Maple.exteriorCost 16377) < 35122)

private theorem chainMini6v37h38n369m399_103 : ChainAt 369 399 38 6735 86082 6 6 37 37919 35122 38049 :=
  ChainAt.cons partMini6v37h38n369m399_103 (ChainAt.cons partMini6v37h38n369m399_104 (ChainAt.cons partMini6v37h38n369m399_105 (ChainAt.cons partMini6v37h38n369m399_106 (ChainAt.cons partMini6v37h38n369m399_107 (chainMini6v37h38n369m399_108)))))

private theorem partMini6v37h38n369m399_109 : entry 369 399 38 6735 86082 6 6 37 39476 39061 1 5 329921 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_110 : entry 369 399 38 6735 86082 6 6 37 39061 38133 2 6 327030 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_111 : entry 369 399 38 6735 86082 6 6 37 38133 36978 2 6 320456 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_112 : entry 369 399 38 6735 86082 6 6 37 36978 35091 2 6 312053 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_113 : entry 369 399 38 6735 86082 6 6 37 35091 32144 2 6 297730 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_114 : entry 369 399 38 6735 86082 6 6 37 32144 27254 2 6 273603 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_115 : entry 369 399 38 6735 86082 6 6 37 27254 20053 2 6 226763 38049 40976 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_116 : entry 369 399 38 6735 86082 6 6 37 20053 9539 2 7 115960 38049 40976 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_117 : ChainAt 369 399 38 6735 86082 6 6 37 9539 38049 40976 :=
  ChainAt.close (by decide +kernel : min 40976 (Maple.exteriorCost 9539) < 38049)

private theorem chainMini6v37h38n369m399_111 : ChainAt 369 399 38 6735 86082 6 6 37 38133 38049 40976 :=
  ChainAt.cons partMini6v37h38n369m399_111 (ChainAt.cons partMini6v37h38n369m399_112 (ChainAt.cons partMini6v37h38n369m399_113 (ChainAt.cons partMini6v37h38n369m399_114 (ChainAt.cons partMini6v37h38n369m399_115 (ChainAt.cons partMini6v37h38n369m399_116 (chainMini6v37h38n369m399_117))))))

private theorem chainMini6v37h38n369m399_100 : ChainAt 369 399 38 6735 86082 6 6 37 39476 35122 40976 :=
  ChainAt.split (mid:=38049) (ChainAt.cons partMini6v37h38n369m399_101 (ChainAt.cons partMini6v37h38n369m399_102 (chainMini6v37h38n369m399_103))) (ChainAt.cons partMini6v37h38n369m399_109 (ChainAt.cons partMini6v37h38n369m399_110 (chainMini6v37h38n369m399_111)))

private theorem partMini6v37h38n369m399_119 : entry 369 399 38 6735 86082 6 6 37 41297 39489 1 5 335712 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_120 : entry 369 399 38 6735 86082 6 6 37 39489 38955 2 5 323027 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_121 : entry 369 399 38 6735 86082 6 6 37 38955 38199 2 6 319169 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_122 : entry 369 399 38 6735 86082 6 6 37 38199 36861 2 6 313612 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_123 : entry 369 399 38 6735 86082 6 6 37 36861 34711 2 6 303484 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_124 : entry 369 399 38 6735 86082 6 6 37 34711 31402 2 6 286325 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_125 : entry 369 399 38 6735 86082 6 6 37 31402 26132 2 6 257231 40976 43903 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_126 : entry 369 399 38 6735 86082 6 6 37 26132 18252 2 6 200051 40976 43903 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_127 : ChainAt 369 399 38 6735 86082 6 6 37 18252 40976 43903 :=
  ChainAt.close (by decide +kernel : min 43903 (Maple.exteriorCost 18252) < 40976)

private theorem chainMini6v37h38n369m399_122 : ChainAt 369 399 38 6735 86082 6 6 37 38199 40976 43903 :=
  ChainAt.cons partMini6v37h38n369m399_122 (ChainAt.cons partMini6v37h38n369m399_123 (ChainAt.cons partMini6v37h38n369m399_124 (ChainAt.cons partMini6v37h38n369m399_125 (ChainAt.cons partMini6v37h38n369m399_126 (chainMini6v37h38n369m399_127)))))

private theorem partMini6v37h38n369m399_128 : entry 369 399 38 6735 86082 6 6 37 41297 39542 1 6 328857 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_129 : entry 369 399 38 6735 86082 6 6 37 39542 38928 2 5 316105 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_130 : entry 369 399 38 6735 86082 6 6 37 38928 38033 2 6 311498 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_131 : entry 369 399 38 6735 86082 6 6 37 38033 36518 2 6 304635 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_132 : entry 369 399 38 6735 86082 6 6 37 36518 34090 2 6 292581 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_133 : entry 369 399 38 6735 86082 6 6 37 34090 30213 2 6 271918 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_134 : entry 369 399 38 6735 86082 6 6 37 30213 24200 2 6 234249 43903 46830 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_135 : entry 369 399 38 6735 86082 6 6 37 24200 15250 2 6 151743 43903 46830 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_136 : ChainAt 369 399 38 6735 86082 6 6 37 15250 43903 46830 :=
  ChainAt.close (by decide +kernel : min 46830 (Maple.exteriorCost 15250) < 43903)

private theorem chainMini6v37h38n369m399_131 : ChainAt 369 399 38 6735 86082 6 6 37 38033 43903 46830 :=
  ChainAt.cons partMini6v37h38n369m399_131 (ChainAt.cons partMini6v37h38n369m399_132 (ChainAt.cons partMini6v37h38n369m399_133 (ChainAt.cons partMini6v37h38n369m399_134 (ChainAt.cons partMini6v37h38n369m399_135 (chainMini6v37h38n369m399_136)))))

private theorem chainMini6v37h38n369m399_118 : ChainAt 369 399 38 6735 86082 6 6 37 41297 40976 46830 :=
  ChainAt.split (mid:=43903) (ChainAt.cons partMini6v37h38n369m399_119 (ChainAt.cons partMini6v37h38n369m399_120 (ChainAt.cons partMini6v37h38n369m399_121 (chainMini6v37h38n369m399_122)))) (ChainAt.cons partMini6v37h38n369m399_128 (ChainAt.cons partMini6v37h38n369m399_129 (ChainAt.cons partMini6v37h38n369m399_130 (chainMini6v37h38n369m399_131))))

private theorem chainMini6v37h38n369m399_98 : ChainAt 369 399 38 6735 86082 6 6 37 41297 35122 46830 :=
  ChainAt.split (mid:=40976) (ChainAt.cons partMini6v37h38n369m399_99 (chainMini6v37h38n369m399_100)) (chainMini6v37h38n369m399_118)

private theorem chainMini6v37h38n369m399_60 : ChainAt 369 399 38 6735 86082 6 6 37 41297 23415 46830 :=
  ChainAt.split (mid:=35122) (ChainAt.cons partMini6v37h38n369m399_61 (chainMini6v37h38n369m399_62)) (chainMini6v37h38n369m399_98)

private theorem chainMini6v37h38n369m399_6 : ChainAt 369 399 38 6735 86082 6 6 37 41297 0 46830 :=
  ChainAt.split (mid:=23415) (ChainAt.cons partMini6v37h38n369m399_7 (chainMini6v37h38n369m399_8)) (chainMini6v37h38n369m399_60)

private theorem partMini6v37h38n369m399_137 : entry 369 399 38 6735 86082 6 6 37 44637 41802 1 5 345259 46830 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_141 : entry 369 399 38 6735 86082 6 6 37 41802 39898 1 6 325375 46830 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_143 : entry 369 399 38 6735 86082 6 6 37 39898 39349 1 6 311172 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_144 : entry 369 399 38 6735 86082 6 6 37 39349 38720 2 6 306931 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_145 : entry 369 399 38 6735 86082 6 6 37 38720 37443 2 6 301984 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_146 : entry 369 399 38 6735 86082 6 6 37 37443 35394 2 6 291629 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_147 : entry 369 399 38 6735 86082 6 6 37 35394 32177 2 6 274015 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_148 : entry 369 399 38 6735 86082 6 6 37 32177 26937 2 6 243144 46830 49367 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_149 : entry 369 399 38 6735 86082 6 6 37 26937 18907 2 6 177762 46830 49367 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_150 : ChainAt 369 399 38 6735 86082 6 6 37 18907 46830 49367 :=
  ChainAt.close (by decide +kernel : min 49367 (Maple.exteriorCost 18907) < 46830)

private theorem chainMini6v37h38n369m399_145 : ChainAt 369 399 38 6735 86082 6 6 37 38720 46830 49367 :=
  ChainAt.cons partMini6v37h38n369m399_145 (ChainAt.cons partMini6v37h38n369m399_146 (ChainAt.cons partMini6v37h38n369m399_147 (ChainAt.cons partMini6v37h38n369m399_148 (ChainAt.cons partMini6v37h38n369m399_149 (chainMini6v37h38n369m399_150)))))

private theorem partMini6v37h38n369m399_151 : entry 369 399 38 6735 86082 6 6 37 39898 39260 2 6 304287 49367 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_152 : entry 369 399 38 6735 86082 6 6 37 39260 38368 2 6 299163 49367 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_153 : entry 369 399 38 6735 86082 6 6 37 38368 36763 2 5 291815 49367 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_154 : entry 369 399 38 6735 86082 6 6 37 36763 34139 2 5 277990 49367 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_155 : entry 369 399 38 6735 86082 6 6 37 34139 29848 2 6 253348 49367 51904 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_156 : entry 369 399 38 6735 86082 6 6 37 29848 23048 2 6 204672 49367 51904 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_157 : ChainAt 369 399 38 6735 86082 6 6 37 23048 49367 51904 :=
  ChainAt.close (by decide +kernel : min 51904 (Maple.exteriorCost 23048) < 49367)

private theorem chainMini6v37h38n369m399_153 : ChainAt 369 399 38 6735 86082 6 6 37 38368 49367 51904 :=
  ChainAt.cons partMini6v37h38n369m399_153 (ChainAt.cons partMini6v37h38n369m399_154 (ChainAt.cons partMini6v37h38n369m399_155 (ChainAt.cons partMini6v37h38n369m399_156 (chainMini6v37h38n369m399_157))))

private theorem chainMini6v37h38n369m399_142 : ChainAt 369 399 38 6735 86082 6 6 37 39898 46830 51904 :=
  ChainAt.split (mid:=49367) (ChainAt.cons partMini6v37h38n369m399_143 (ChainAt.cons partMini6v37h38n369m399_144 (chainMini6v37h38n369m399_145))) (ChainAt.cons partMini6v37h38n369m399_151 (ChainAt.cons partMini6v37h38n369m399_152 (chainMini6v37h38n369m399_153)))

private theorem partMini6v37h38n369m399_158 : entry 369 399 38 6735 86082 6 6 37 41802 39859 1 5 312326 51904 56979 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_160 : entry 369 399 38 6735 86082 6 6 37 39859 39200 2 5 296738 51904 54441 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_161 : entry 369 399 38 6735 86082 6 6 37 39200 37916 2 6 291217 51904 54441 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_162 : entry 369 399 38 6735 86082 6 6 37 37916 35731 2 6 280072 51904 54441 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_163 : entry 369 399 38 6735 86082 6 6 37 35731 31990 2 6 259713 51904 54441 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_164 : entry 369 399 38 6735 86082 6 6 37 31990 26076 2 6 219086 51904 54441 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_165 : entry 369 399 38 6735 86082 6 6 37 26076 16840 2 7 111719 51904 54441 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_166 : ChainAt 369 399 38 6735 86082 6 6 37 16840 51904 54441 :=
  ChainAt.close (by decide +kernel : min 54441 (Maple.exteriorCost 16840) < 51904)

private theorem chainMini6v37h38n369m399_162 : ChainAt 369 399 38 6735 86082 6 6 37 37916 51904 54441 :=
  ChainAt.cons partMini6v37h38n369m399_162 (ChainAt.cons partMini6v37h38n369m399_163 (ChainAt.cons partMini6v37h38n369m399_164 (ChainAt.cons partMini6v37h38n369m399_165 (chainMini6v37h38n369m399_166))))

private theorem partMini6v37h38n369m399_167 : entry 369 399 38 6735 86082 6 6 37 39859 38903 2 6 289115 54441 56979 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_168 : entry 369 399 38 6735 86082 6 6 37 38903 37106 2 6 280697 54441 56979 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_169 : entry 369 399 38 6735 86082 6 6 37 37106 34269 2 6 263945 54441 56979 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_170 : entry 369 399 38 6735 86082 6 6 37 34269 29542 2 6 234291 54441 56979 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_171 : entry 369 399 38 6735 86082 6 6 37 29542 22257 2 6 168454 54441 56979 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_172 : ChainAt 369 399 38 6735 86082 6 6 37 22257 54441 56979 :=
  ChainAt.close (by decide +kernel : min 56979 (Maple.exteriorCost 22257) < 54441)

private theorem chainMini6v37h38n369m399_169 : ChainAt 369 399 38 6735 86082 6 6 37 37106 54441 56979 :=
  ChainAt.cons partMini6v37h38n369m399_169 (ChainAt.cons partMini6v37h38n369m399_170 (ChainAt.cons partMini6v37h38n369m399_171 (chainMini6v37h38n369m399_172)))

private theorem chainMini6v37h38n369m399_159 : ChainAt 369 399 38 6735 86082 6 6 37 39859 51904 56979 :=
  ChainAt.split (mid:=54441) (ChainAt.cons partMini6v37h38n369m399_160 (ChainAt.cons partMini6v37h38n369m399_161 (chainMini6v37h38n369m399_162))) (ChainAt.cons partMini6v37h38n369m399_167 (ChainAt.cons partMini6v37h38n369m399_168 (chainMini6v37h38n369m399_169)))

private theorem chainMini6v37h38n369m399_140 : ChainAt 369 399 38 6735 86082 6 6 37 41802 46830 56979 :=
  ChainAt.split (mid:=51904) (ChainAt.cons partMini6v37h38n369m399_141 (chainMini6v37h38n369m399_142)) (ChainAt.cons partMini6v37h38n369m399_158 (chainMini6v37h38n369m399_159))

private theorem partMini6v37h38n369m399_173 : entry 369 399 38 6735 86082 6 6 37 41802 39788 1 6 298004 56979 67128 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_176 : entry 369 399 38 6735 86082 6 6 37 39788 38300 2 6 280406 56979 59516 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_177 : entry 369 399 38 6735 86082 6 6 37 38300 35811 2 6 266441 56979 59516 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_178 : entry 369 399 38 6735 86082 6 6 37 35811 31539 2 6 240681 56979 59516 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_179 : entry 369 399 38 6735 86082 6 6 37 31539 24910 2 6 184590 56979 59516 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_180 : ChainAt 369 399 38 6735 86082 6 6 37 24910 56979 59516 :=
  ChainAt.close (by decide +kernel : min 59516 (Maple.exteriorCost 24910) < 56979)

private theorem chainMini6v37h38n369m399_178 : ChainAt 369 399 38 6735 86082 6 6 37 35811 56979 59516 :=
  ChainAt.cons partMini6v37h38n369m399_178 (ChainAt.cons partMini6v37h38n369m399_179 (chainMini6v37h38n369m399_180))

private theorem partMini6v37h38n369m399_181 : entry 369 399 38 6735 86082 6 6 37 39788 37980 2 6 271805 59516 62053 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_182 : entry 369 399 38 6735 86082 6 6 37 37980 35068 2 6 253717 59516 62053 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_183 : entry 369 399 38 6735 86082 6 6 37 35068 30271 2 6 220274 59516 62053 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_184 : entry 369 399 38 6735 86082 6 6 37 30271 22822 2 6 137645 59516 62053 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_185 : ChainAt 369 399 38 6735 86082 6 6 37 22822 59516 62053 :=
  ChainAt.close (by decide +kernel : min 62053 (Maple.exteriorCost 22822) < 59516)

private theorem chainMini6v37h38n369m399_183 : ChainAt 369 399 38 6735 86082 6 6 37 35068 59516 62053 :=
  ChainAt.cons partMini6v37h38n369m399_183 (ChainAt.cons partMini6v37h38n369m399_184 (chainMini6v37h38n369m399_185))

private theorem chainMini6v37h38n369m399_175 : ChainAt 369 399 38 6735 86082 6 6 37 39788 56979 62053 :=
  ChainAt.split (mid:=59516) (ChainAt.cons partMini6v37h38n369m399_176 (ChainAt.cons partMini6v37h38n369m399_177 (chainMini6v37h38n369m399_178))) (ChainAt.cons partMini6v37h38n369m399_181 (ChainAt.cons partMini6v37h38n369m399_182 (chainMini6v37h38n369m399_183)))

private theorem partMini6v37h38n369m399_187 : entry 369 399 38 6735 86082 6 6 37 39788 37610 2 6 262610 62053 64590 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_188 : entry 369 399 38 6735 86082 6 6 37 37610 33987 2 6 239125 62053 64590 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_189 : entry 369 399 38 6735 86082 6 6 37 33987 28216 2 6 190658 62053 64590 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_190 : ChainAt 369 399 38 6735 86082 6 6 37 28216 62053 64590 :=
  ChainAt.close (by decide +kernel : min 64590 (Maple.exteriorCost 28216) < 62053)

private theorem chainMini6v37h38n369m399_189 : ChainAt 369 399 38 6735 86082 6 6 37 33987 62053 64590 :=
  ChainAt.cons partMini6v37h38n369m399_189 (chainMini6v37h38n369m399_190)

private theorem partMini6v37h38n369m399_191 : entry 369 399 38 6735 86082 6 6 37 39788 37539 2 6 252705 64590 67128 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_192 : entry 369 399 38 6735 86082 6 6 37 37539 33668 2 6 226505 64590 67128 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_193 : entry 369 399 38 6735 86082 6 6 37 33668 27567 2 6 166229 64590 67128 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_194 : ChainAt 369 399 38 6735 86082 6 6 37 27567 64590 67128 :=
  ChainAt.close (by decide +kernel : min 67128 (Maple.exteriorCost 27567) < 64590)

private theorem chainMini6v37h38n369m399_193 : ChainAt 369 399 38 6735 86082 6 6 37 33668 64590 67128 :=
  ChainAt.cons partMini6v37h38n369m399_193 (chainMini6v37h38n369m399_194)

private theorem chainMini6v37h38n369m399_186 : ChainAt 369 399 38 6735 86082 6 6 37 39788 62053 67128 :=
  ChainAt.split (mid:=64590) (ChainAt.cons partMini6v37h38n369m399_187 (ChainAt.cons partMini6v37h38n369m399_188 (chainMini6v37h38n369m399_189))) (ChainAt.cons partMini6v37h38n369m399_191 (ChainAt.cons partMini6v37h38n369m399_192 (chainMini6v37h38n369m399_193)))

private theorem chainMini6v37h38n369m399_174 : ChainAt 369 399 38 6735 86082 6 6 37 39788 56979 67128 :=
  ChainAt.split (mid:=62053) (chainMini6v37h38n369m399_175) (chainMini6v37h38n369m399_186)

private theorem chainMini6v37h38n369m399_139 : ChainAt 369 399 38 6735 86082 6 6 37 41802 46830 67128 :=
  ChainAt.split (mid:=56979) (chainMini6v37h38n369m399_140) (ChainAt.cons partMini6v37h38n369m399_173 (chainMini6v37h38n369m399_174))

private theorem partMini6v37h38n369m399_195 : entry 369 399 38 6735 86082 6 6 37 41802 39427 1 6 264004 67128 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_198 : entry 369 399 38 6735 86082 6 6 37 39427 36862 2 6 237669 67128 70905 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_199 : entry 369 399 38 6735 86082 6 6 37 36862 32704 2 6 203497 67128 70905 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_200 : entry 369 399 38 6735 86082 6 6 37 32704 24882 2 7 103115 67128 70905 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_201 : ChainAt 369 399 38 6735 86082 6 6 37 24882 67128 70905 :=
  ChainAt.close (by decide +kernel : min 70905 (Maple.exteriorCost 24882) < 67128)

private theorem partMini6v37h38n369m399_202 : entry 369 399 38 6735 86082 6 6 37 39427 36365 2 6 218896 70905 74682 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_203 : entry 369 399 38 6735 86082 6 6 37 36365 31427 2 6 167393 70905 74682 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_204 : ChainAt 369 399 38 6735 86082 6 6 37 31427 70905 74682 :=
  ChainAt.close (by decide +kernel : min 74682 (Maple.exteriorCost 31427) < 70905)

private theorem chainMini6v37h38n369m399_197 : ChainAt 369 399 38 6735 86082 6 6 37 39427 67128 74682 :=
  ChainAt.split (mid:=70905) (ChainAt.cons partMini6v37h38n369m399_198 (ChainAt.cons partMini6v37h38n369m399_199 (ChainAt.cons partMini6v37h38n369m399_200 (chainMini6v37h38n369m399_201)))) (ChainAt.cons partMini6v37h38n369m399_202 (ChainAt.cons partMini6v37h38n369m399_203 (chainMini6v37h38n369m399_204)))

private theorem partMini6v37h38n369m399_205 : entry 369 399 38 6735 86082 6 6 37 39427 37155 2 6 196005 74682 1000000 = true := by
  decide +kernel

private theorem partMini6v37h38n369m399_206 : entry 369 399 38 6735 86082 6 6 37 37155 31859 2 6 147539 74682 1000000 = true := by
  decide +kernel

private theorem chainMini6v37h38n369m399_207 : ChainAt 369 399 38 6735 86082 6 6 37 31859 74682 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31859) < 74682)

private theorem chainMini6v37h38n369m399_196 : ChainAt 369 399 38 6735 86082 6 6 37 39427 67128 1000000 :=
  ChainAt.split (mid:=74682) (chainMini6v37h38n369m399_197) (ChainAt.cons partMini6v37h38n369m399_205 (ChainAt.cons partMini6v37h38n369m399_206 (chainMini6v37h38n369m399_207)))

private theorem chainMini6v37h38n369m399_138 : ChainAt 369 399 38 6735 86082 6 6 37 41802 46830 1000000 :=
  ChainAt.split (mid:=67128) (chainMini6v37h38n369m399_139) (ChainAt.cons partMini6v37h38n369m399_195 (chainMini6v37h38n369m399_196))

private theorem chainMini6v37h38n369m399_4 : ChainAt 369 399 38 6735 86082 6 6 37 44637 0 1000000 :=
  ChainAt.split (mid:=46830) (ChainAt.cons partMini6v37h38n369m399_5 (chainMini6v37h38n369m399_6)) (ChainAt.cons partMini6v37h38n369m399_137 (chainMini6v37h38n369m399_138))

theorem coverMini6v37h38n369m399 : Covers 369 399 38 6735 86082 6 6 37 :=
  ChainAt.cons partMini6v37h38n369m399_0 (ChainAt.cons partMini6v37h38n369m399_1 (ChainAt.cons partMini6v37h38n369m399_2 (ChainAt.cons partMini6v37h38n369m399_3 (chainMini6v37h38n369m399_4))))

private theorem gainMini6v37h38n369m399 : WorstPoint.Gram.checkGain false 6 5331 369 31 = true := by
  decide +kernel

private theorem tollMini6v37h38n369m399 : PairRay.CrestPrime.toll 369 399 6 399 ≤ 6735*369 := by
  decide +kernel

theorem rangeMini6v37h38n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 37 ≤ B.card) (hB : B.card ≤ 38) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=6) (H:=6) (p:=6735) (L:=86082) (m:=38) (v:=37) (P:=5331)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v37h38n369m399 (by decide) gainMini6v37h38n369m399
    (by decide) (by decide) coverMini6v37h38n369m399

end Conjectures.Erdos272.ShortBound.Skerry
