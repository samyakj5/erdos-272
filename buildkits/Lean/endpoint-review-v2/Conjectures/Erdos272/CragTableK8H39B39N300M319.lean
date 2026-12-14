module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000


private theorem part_0 : entry 300 319 39 8 8 39 973620 1110346 111073 254000 159733 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 39 8 8 39 973620 1110346 111073 159733 115004 0 4 802667 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 39 8 8 39 973620 1110346 111073 115004 97244 0 5 681579 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 39 8 8 39 973620 1110346 111073 97244 91998 0 6 627014 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 39 8 8 39 973620 1110346 111073 91998 90583 0 6 609958 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 39 8 8 39 973620 1110346 111073 90583 87399 0 6 605275 0 100730 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 39 8 8 39 973620 1110346 111073 87399 79308 0 7 594601 0 50365 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 39 8 8 39 973620 1110346 111073 79308 74293 2 7 566568 0 50365 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 39 8 8 39 973620 1110346 111073 74293 69805 2 8 548469 0 50365 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 39 8 8 39 973620 1110346 111073 69805 65287 2 8 531747 0 50365 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 39 8 8 39 973620 1110346 111073 65287 61536 2 8 514361 0 50365 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 39 8 8 39 973620 1110346 111073 61536 58436 2 8 499464 0 50365 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 39 8 8 39 973620 1110346 111073 58436 0 2 8 486805 0 50365 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 79308 0 50365 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.endAt part_14)))))

private theorem part_15 : entry 300 319 39 8 8 39 973620 1110346 111073 87399 84655 0 7 555100 50365 100730 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 39 8 8 39 973620 1110346 111073 84655 79195 2 7 544033 50365 75547 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 39 8 8 39 973620 1110346 111073 79195 74777 2 7 521232 50365 75547 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 39 8 8 39 973620 1110346 111073 74777 70627 2 7 501935 50365 75547 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 39 8 8 39 973620 1110346 111073 70627 67408 2 7 483018 50365 75547 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 39 8 8 39 973620 1110346 111073 67408 64750 2 7 467751 50365 75547 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 39 8 8 39 973620 1110346 111073 64750 62823 2 7 454707 50365 75547 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 39 8 8 39 973620 1110346 111073 62823 61339 2 7 444978 50365 75547 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 39 8 8 39 973620 1110346 111073 61339 60084 2 7 437317 50365 75547 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 39 8 8 39 973620 1110346 111073 60084 0 2 8 430718 50365 62956 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 39 8 8 39 973620 1110346 111073 60084 58223 2 7 410365 62956 75547 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 39 8 8 39 973620 1110346 111073 58223 56955 2 7 399372 62956 75547 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 39 8 8 39 973620 1110346 111073 56955 0 2 8 391669 62956 69251 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 39 8 8 39 973620 1110346 111073 56955 0 2 7 379365 69251 75547 = true := by
  decide +kernel

private theorem chain_29 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 56955 62956 75547 :=
  ChainAt.split (mid:=69251) (ChainAt.endAt part_30) (ChainAt.endAt part_31)

private theorem chain_27 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 60084 62956 75547 :=
  ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29))

private theorem chain_25 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 60084 50365 75547 :=
  ChainAt.split (mid:=62956) (ChainAt.endAt part_26) (chain_27)

private theorem part_32 : entry 300 319 39 8 8 39 973620 1110346 111073 84655 82824 0 7 518465 75547 100730 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 39 8 8 39 973620 1110346 111073 82824 79367 2 7 510054 75547 88138 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 39 8 8 39 973620 1110346 111073 79367 76240 2 7 493708 75547 88138 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 39 8 8 39 973620 1110346 111073 76240 73088 2 7 478348 75547 88138 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 39 8 8 39 973620 1110346 111073 73088 70432 2 7 462242 75547 88138 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 39 8 8 39 973620 1110346 111073 70432 68152 2 7 448126 75547 88138 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 39 8 8 39 973620 1110346 111073 68152 66318 2 7 435563 75547 88138 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 39 8 8 39 973620 1110346 111073 66318 64872 2 7 425126 75547 88138 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 39 8 8 39 973620 1110346 111073 64872 62636 2 7 416670 75547 81842 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 39 8 8 39 973620 1110346 111073 62636 60921 2 7 403161 75547 81842 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 39 8 8 39 973620 1110346 111073 60921 59564 2 7 392406 75547 81842 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 39 8 8 39 973620 1110346 111073 59564 57971 2 7 383626 75547 78694 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 39 8 8 39 973620 1110346 111073 57971 56800 2 7 372986 75547 78694 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 39 8 8 39 973620 1110346 111073 56800 0 2 7 364912 75547 78694 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 39 8 8 39 973620 1110346 111073 59564 58268 2 7 377089 78694 81842 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 39 8 8 39 973620 1110346 111073 58268 57223 2 7 368170 78694 81842 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 39 8 8 39 973620 1110346 111073 57223 56528 2 7 360770 78694 81842 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 39 8 8 39 973620 1110346 111073 56528 0 2 7 355738 78694 81842 = true := by
  decide +kernel

private theorem chain_45 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 59564 75547 81842 :=
  ChainAt.split (mid:=78694) (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.endAt part_48))) (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.endAt part_52))))

private theorem part_53 : entry 300 319 39 8 8 39 973620 1110346 111073 64872 63071 2 7 405336 81842 88138 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 39 8 8 39 973620 1110346 111073 63071 61579 2 7 393880 81842 88138 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 39 8 8 39 973620 1110346 111073 61579 59756 2 7 384058 81842 84990 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 39 8 8 39 973620 1110346 111073 59756 58498 2 7 371599 81842 84990 = true := by
  decide +kernel

private theorem part_58 : entry 300 319 39 8 8 39 973620 1110346 111073 58498 57642 2 7 362676 81842 84990 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 39 8 8 39 973620 1110346 111073 57642 56919 2 7 356437 81842 84990 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 39 8 8 39 973620 1110346 111073 56919 0 2 7 351053 81842 84990 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 39 8 8 39 973620 1110346 111073 61579 60035 2 7 377391 84990 88138 = true := by
  decide +kernel

private theorem part_62 : entry 300 319 39 8 8 39 973620 1110346 111073 60035 58917 2 7 366503 84990 88138 = true := by
  decide +kernel

private theorem part_63 : entry 300 319 39 8 8 39 973620 1110346 111073 58917 58033 2 7 358345 84990 88138 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 39 8 8 39 973620 1110346 111073 58033 57425 2 7 351716 84990 88138 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 39 8 8 39 973620 1110346 111073 57425 0 2 7 347059 84990 88138 = true := by
  decide +kernel

private theorem chain_55 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 61579 81842 88138 :=
  ChainAt.split (mid:=84990) (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.endAt part_60))))) (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (ChainAt.endAt part_65)))))

private theorem chain_41 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 64872 75547 88138 :=
  ChainAt.split (mid:=81842) (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (chain_45)))) (ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55)))

private theorem part_66 : entry 300 319 39 8 8 39 973620 1110346 111073 82824 79919 2 7 494943 88138 100730 = true := by
  decide +kernel

private theorem part_67 : entry 300 319 39 8 8 39 973620 1110346 111073 79919 77262 2 7 480276 88138 100730 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 39 8 8 39 973620 1110346 111073 77262 74446 2 7 466360 88138 100730 = true := by
  decide +kernel

private theorem part_69 : entry 300 319 39 8 8 39 973620 1110346 111073 74446 72129 2 7 451023 88138 100730 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 39 8 8 39 973620 1110346 111073 72129 70107 2 7 437895 88138 100730 = true := by
  decide +kernel

private theorem part_71 : entry 300 319 39 8 8 39 973620 1110346 111073 70107 68488 2 7 426017 88138 100730 = true := by
  decide +kernel

private theorem part_73 : entry 300 319 39 8 8 39 973620 1110346 111073 68488 66147 2 7 416194 88138 94434 = true := by
  decide +kernel

private theorem part_74 : entry 300 319 39 8 8 39 973620 1110346 111073 66147 64363 2 7 401441 88138 94434 = true := by
  decide +kernel

private theorem part_75 : entry 300 319 39 8 8 39 973620 1110346 111073 64363 62981 2 7 389708 88138 94434 = true := by
  decide +kernel

private theorem part_77 : entry 300 319 39 8 8 39 973620 1110346 111073 62981 61286 2 7 380291 88138 91286 = true := by
  decide +kernel

private theorem part_78 : entry 300 319 39 8 8 39 973620 1110346 111073 61286 59969 2 7 368305 88138 91286 = true := by
  decide +kernel

private theorem part_79 : entry 300 319 39 8 8 39 973620 1110346 111073 59969 59031 2 7 358621 88138 91286 = true := by
  decide +kernel

private theorem part_80 : entry 300 319 39 8 8 39 973620 1110346 111073 59031 58333 2 7 351504 88138 91286 = true := by
  decide +kernel

private theorem part_81 : entry 300 319 39 8 8 39 973620 1110346 111073 58333 57755 2 7 346079 88138 91286 = true := by
  decide +kernel

private theorem part_82 : entry 300 319 39 8 8 39 973620 1110346 111073 57755 0 2 7 341497 88138 91286 = true := by
  decide +kernel

private theorem part_83 : entry 300 319 39 8 8 39 973620 1110346 111073 62981 61453 2 7 373341 91286 94434 = true := by
  decide +kernel

private theorem part_84 : entry 300 319 39 8 8 39 973620 1110346 111073 61453 60243 2 7 362152 91286 94434 = true := by
  decide +kernel

private theorem part_85 : entry 300 319 39 8 8 39 973620 1110346 111073 60243 59400 2 7 352948 91286 94434 = true := by
  decide +kernel

private theorem part_86 : entry 300 319 39 8 8 39 973620 1110346 111073 59400 58694 2 7 346337 91286 94434 = true := by
  decide +kernel

private theorem part_87 : entry 300 319 39 8 8 39 973620 1110346 111073 58694 58204 2 7 340663 91286 94434 = true := by
  decide +kernel

private theorem part_88 : entry 300 319 39 8 8 39 973620 1110346 111073 58204 0 2 7 336648 91286 94434 = true := by
  decide +kernel

private theorem chain_76 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 62981 88138 94434 :=
  ChainAt.split (mid:=91286) (ChainAt.cons part_77 (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.endAt part_82)))))) (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (ChainAt.cons part_87 (ChainAt.endAt part_88))))))

private theorem chain_73 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 68488 88138 94434 :=
  ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (chain_76)))

private theorem part_89 : entry 300 319 39 8 8 39 973620 1110346 111073 68488 66470 2 7 404366 94434 100730 = true := by
  decide +kernel

private theorem part_90 : entry 300 319 39 8 8 39 973620 1110346 111073 66470 64980 2 7 390906 94434 100730 = true := by
  decide +kernel

private theorem part_92 : entry 300 319 39 8 8 39 973620 1110346 111073 64980 63147 2 7 380558 94434 97582 = true := by
  decide +kernel

private theorem part_93 : entry 300 319 39 8 8 39 973620 1110346 111073 63147 61626 2 7 367282 94434 97582 = true := by
  decide +kernel

private theorem part_94 : entry 300 319 39 8 8 39 973620 1110346 111073 61626 60435 2 7 355749 94434 97582 = true := by
  decide +kernel

private theorem part_95 : entry 300 319 39 8 8 39 973620 1110346 111073 60435 59577 2 7 346344 94434 97582 = true := by
  decide +kernel

private theorem part_96 : entry 300 319 39 8 8 39 973620 1110346 111073 59577 59006 2 7 339342 94434 97582 = true := by
  decide +kernel

private theorem part_97 : entry 300 319 39 8 8 39 973620 1110346 111073 59006 58633 2 7 334568 94434 97582 = true := by
  decide +kernel

private theorem part_98 : entry 300 319 39 8 8 39 973620 1110346 111073 58633 0 2 7 331396 94434 97582 = true := by
  decide +kernel

private theorem part_99 : entry 300 319 39 8 8 39 973620 1110346 111073 64980 63412 2 7 373457 97582 100730 = true := by
  decide +kernel

private theorem part_100 : entry 300 319 39 8 8 39 973620 1110346 111073 63412 62150 2 7 361697 97582 100730 = true := by
  decide +kernel

private theorem part_101 : entry 300 319 39 8 8 39 973620 1110346 111073 62150 61069 2 7 351831 97582 100730 = true := by
  decide +kernel

private theorem part_102 : entry 300 319 39 8 8 39 973620 1110346 111073 61069 60271 2 7 343062 97582 100730 = true := by
  decide +kernel

private theorem part_103 : entry 300 319 39 8 8 39 973620 1110346 111073 60271 59774 2 7 336378 97582 100730 = true := by
  decide +kernel

private theorem part_104 : entry 300 319 39 8 8 39 973620 1110346 111073 59774 59357 2 7 332118 97582 100730 = true := by
  decide +kernel

private theorem part_105 : entry 300 319 39 8 8 39 973620 1110346 111073 59357 0 2 7 328482 97582 100730 = true := by
  decide +kernel

private theorem chain_91 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 64980 94434 100730 :=
  ChainAt.split (mid:=97582) (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (ChainAt.endAt part_98))))))) (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.endAt part_105)))))))

private theorem chain_89 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 68488 94434 100730 :=
  ChainAt.cons part_89 (ChainAt.cons part_90 (chain_91))

private theorem chain_72 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 68488 88138 100730 :=
  ChainAt.split (mid:=94434) (chain_73) (chain_89)

private theorem chain_33 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 82824 75547 100730 :=
  ChainAt.split (mid:=88138) (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (chain_41)))))))) (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (chain_72)))))))

private theorem chain_16 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 84655 50365 100730 :=
  ChainAt.split (mid:=75547) (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))))))) (ChainAt.cons part_32 (chain_33))

private theorem chain_7 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 87399 0 100730 :=
  ChainAt.split (mid:=50365) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_15 (chain_16))

private theorem part_106 : entry 300 319 39 8 8 39 973620 1110346 111073 90583 86232 0 7 517608 100730 1000000 = true := by
  decide +kernel

private theorem part_107 : entry 300 319 39 8 8 39 973620 1110346 111073 86232 84606 0 7 496001 100730 1000000 = true := by
  decide +kernel

private theorem part_109 : entry 300 319 39 8 8 39 973620 1110346 111073 84606 82773 0 7 487614 100730 143679 = true := by
  decide +kernel

private theorem part_111 : entry 300 319 39 8 8 39 973620 1110346 111073 82773 81561 2 7 477934 100730 122204 = true := by
  decide +kernel

private theorem part_113 : entry 300 319 39 8 8 39 973620 1110346 111073 81561 78486 2 7 471393 100730 111467 = true := by
  decide +kernel

private theorem part_114 : entry 300 319 39 8 8 39 973620 1110346 111073 78486 75948 2 7 454251 100730 111467 = true := by
  decide +kernel

private theorem part_115 : entry 300 319 39 8 8 39 973620 1110346 111073 75948 73421 2 7 439443 100730 111467 = true := by
  decide +kernel

private theorem part_116 : entry 300 319 39 8 8 39 973620 1110346 111073 73421 71375 2 7 424018 100730 111467 = true := by
  decide +kernel

private theorem part_117 : entry 300 319 39 8 8 39 973620 1110346 111073 71375 69676 2 7 410963 100730 111467 = true := by
  decide +kernel

private theorem part_118 : entry 300 319 39 8 8 39 973620 1110346 111073 69676 68316 2 8 399683 100730 111467 = true := by
  decide +kernel

private theorem part_120 : entry 300 319 39 8 8 39 973620 1110346 111073 68316 66319 2 7 390335 100730 106098 = true := by
  decide +kernel

private theorem part_121 : entry 300 319 39 8 8 39 973620 1110346 111073 66319 64835 2 8 376025 100730 106098 = true := by
  decide +kernel

private theorem part_122 : entry 300 319 39 8 8 39 973620 1110346 111073 64835 63615 2 8 364883 100730 106098 = true := by
  decide +kernel

private theorem part_124 : entry 300 319 39 8 8 39 973620 1110346 111073 63615 62102 2 8 355354 100730 103414 = true := by
  decide +kernel

private theorem part_125 : entry 300 319 39 8 8 39 973620 1110346 111073 62102 60822 2 8 343009 100730 103414 = true := by
  decide +kernel

private theorem part_126 : entry 300 319 39 8 8 39 973620 1110346 111073 60822 59841 2 8 332044 100730 103414 = true := by
  decide +kernel

private theorem part_127 : entry 300 319 39 8 8 39 973620 1110346 111073 59841 0 2 8 323269 100730 103414 = true := by
  decide +kernel

private theorem part_128 : entry 300 319 39 8 8 39 973620 1110346 111073 63615 61846 2 8 348257 103414 106098 = true := by
  decide +kernel

private theorem part_129 : entry 300 319 39 8 8 39 973620 1110346 111073 61846 60316 2 8 333134 103414 106098 = true := by
  decide +kernel

private theorem part_130 : entry 300 319 39 8 8 39 973620 1110346 111073 60316 0 2 8 319188 103414 106098 = true := by
  decide +kernel

private theorem chain_123 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 63615 100730 106098 :=
  ChainAt.split (mid:=103414) (ChainAt.cons part_124 (ChainAt.cons part_125 (ChainAt.cons part_126 (ChainAt.endAt part_127)))) (ChainAt.cons part_128 (ChainAt.cons part_129 (ChainAt.endAt part_130)))

private theorem part_131 : entry 300 319 39 8 8 39 973620 1110346 111073 68316 66071 2 7 378365 106098 111467 = true := by
  decide +kernel

private theorem part_132 : entry 300 319 39 8 8 39 973620 1110346 111073 66071 64426 2 8 361116 106098 111467 = true := by
  decide +kernel

private theorem part_133 : entry 300 319 39 8 8 39 973620 1110346 111073 64426 63023 2 8 347686 106098 111467 = true := by
  decide +kernel

private theorem part_135 : entry 300 319 39 8 8 39 973620 1110346 111073 63023 61432 2 8 335602 106098 108782 = true := by
  decide +kernel

private theorem part_136 : entry 300 319 39 8 8 39 973620 1110346 111073 61432 0 2 8 321066 106098 108782 = true := by
  decide +kernel

private theorem part_137 : entry 300 319 39 8 8 39 973620 1110346 111073 63023 0 2 8 327434 108782 111467 = true := by
  decide +kernel

private theorem chain_134 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 63023 106098 111467 :=
  ChainAt.split (mid:=108782) (ChainAt.cons part_135 (ChainAt.endAt part_136)) (ChainAt.endAt part_137)

private theorem chain_119 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 68316 100730 111467 :=
  ChainAt.split (mid:=106098) (ChainAt.cons part_120 (ChainAt.cons part_121 (ChainAt.cons part_122 (chain_123)))) (ChainAt.cons part_131 (ChainAt.cons part_132 (ChainAt.cons part_133 (chain_134))))

private theorem part_138 : entry 300 319 39 8 8 39 973620 1110346 111073 81561 77705 2 7 455000 111467 122204 = true := by
  decide +kernel

private theorem part_139 : entry 300 319 39 8 8 39 973620 1110346 111073 77705 74292 2 7 431520 111467 122204 = true := by
  decide +kernel

private theorem part_140 : entry 300 319 39 8 8 39 973620 1110346 111073 74292 71278 2 7 409180 111467 122204 = true := by
  decide +kernel

private theorem part_141 : entry 300 319 39 8 8 39 973620 1110346 111073 71278 68862 2 7 387937 111467 122204 = true := by
  decide +kernel

private theorem part_142 : entry 300 319 39 8 8 39 973620 1110346 111073 68862 66905 2 7 369633 111467 122204 = true := by
  decide +kernel

private theorem part_143 : entry 300 319 39 8 8 39 973620 1110346 111073 66905 65396 2 7 353780 111467 122204 = true := by
  decide +kernel

private theorem part_144 : entry 300 319 39 8 8 39 973620 1110346 111073 65396 64161 2 7 340799 111467 122204 = true := by
  decide +kernel

private theorem part_146 : entry 300 319 39 8 8 39 973620 1110346 111073 64161 62236 2 7 329592 111467 116835 = true := by
  decide +kernel

private theorem part_147 : entry 300 319 39 8 8 39 973620 1110346 111073 62236 0 2 8 310850 111467 116835 = true := by
  decide +kernel

private theorem part_148 : entry 300 319 39 8 8 39 973620 1110346 111073 64161 0 2 7 311545 116835 122204 = true := by
  decide +kernel

private theorem chain_145 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 64161 111467 122204 :=
  ChainAt.split (mid:=116835) (ChainAt.cons part_146 (ChainAt.endAt part_147)) (ChainAt.endAt part_148)

private theorem chain_144 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 65396 111467 122204 :=
  ChainAt.cons part_144 (chain_145)

private theorem chain_112 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 81561 100730 122204 :=
  ChainAt.split (mid:=111467) (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (chain_119))))))) (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (ChainAt.cons part_141 (ChainAt.cons part_142 (ChainAt.cons part_143 (chain_144)))))))

private theorem part_149 : entry 300 319 39 8 8 39 973620 1110346 111073 82773 78353 0 7 444314 122204 143679 = true := by
  decide +kernel

private theorem part_150 : entry 300 319 39 8 8 39 973620 1110346 111073 78353 76009 2 7 415259 122204 143679 = true := by
  decide +kernel

private theorem part_151 : entry 300 319 39 8 8 39 973620 1110346 111073 76009 73830 2 7 398599 122204 143679 = true := by
  decide +kernel

private theorem part_152 : entry 300 319 39 8 8 39 973620 1110346 111073 73830 72012 2 7 382143 122204 143679 = true := by
  decide +kernel

private theorem part_153 : entry 300 319 39 8 8 39 973620 1110346 111073 72012 70589 2 7 367559 122204 143679 = true := by
  decide +kernel

private theorem part_154 : entry 300 319 39 8 8 39 973620 1110346 111073 70589 69364 2 7 355499 122204 143679 = true := by
  decide +kernel

private theorem part_156 : entry 300 319 39 8 8 39 973620 1110346 111073 69364 66413 2 7 344586 122204 132941 = true := by
  decide +kernel

private theorem part_157 : entry 300 319 39 8 8 39 973620 1110346 111073 66413 0 2 7 315743 122204 132941 = true := by
  decide +kernel

private theorem part_158 : entry 300 319 39 8 8 39 973620 1110346 111073 69364 66739 2 8 307294 132941 143679 = true := by
  decide +kernel

private theorem part_159 : entry 300 319 39 8 8 39 973620 1110346 111073 66739 0 2 8 273196 132941 143679 = true := by
  decide +kernel

private theorem chain_155 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 69364 122204 143679 :=
  ChainAt.split (mid:=132941) (ChainAt.cons part_156 (ChainAt.endAt part_157)) (ChainAt.cons part_158 (ChainAt.endAt part_159))

private theorem chain_110 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 82773 100730 143679 :=
  ChainAt.split (mid:=122204) (ChainAt.cons part_111 (chain_112)) (ChainAt.cons part_149 (ChainAt.cons part_150 (ChainAt.cons part_151 (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (chain_155)))))))

private theorem chain_109 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 84606 100730 143679 :=
  ChainAt.cons part_109 (chain_110)

private theorem part_160 : entry 300 319 39 8 8 39 973620 1110346 111073 84606 78540 0 7 414800 143679 1000000 = true := by
  decide +kernel

private theorem part_161 : entry 300 319 39 8 8 39 973620 1110346 111073 78540 75964 0 7 364834 143679 1000000 = true := by
  decide +kernel

private theorem part_162 : entry 300 319 39 8 8 39 973620 1110346 111073 75964 74553 2 7 339735 143679 1000000 = true := by
  decide +kernel

private theorem part_163 : entry 300 319 39 8 8 39 973620 1110346 111073 74553 72662 2 8 324489 143679 1000000 = true := by
  decide +kernel

private theorem part_164 : entry 300 319 39 8 8 39 973620 1110346 111073 72662 70174 2 8 301719 143679 1000000 = true := by
  decide +kernel

private theorem part_165 : entry 300 319 39 8 8 39 973620 1110346 111073 70174 0 2 8 265258 143679 1000000 = true := by
  decide +kernel

private theorem chain_160 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 84606 143679 1000000 :=
  ChainAt.cons part_160 (ChainAt.cons part_161 (ChainAt.cons part_162 (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.endAt part_165)))))

private theorem chain_108 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 84606 100730 1000000 :=
  ChainAt.split (mid:=143679) (chain_109) (chain_160)

private theorem chain_5 : ChainAt 300 319 39 8 8 39 973620 1110346 111073 90583 0 1000000 :=
  ChainAt.split (mid:=100730) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_106 (ChainAt.cons part_107 (chain_108)))

private theorem covered : Covers 300 319 39 8 8 39 973620 1110346 111073 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 39 39 973620 1110346 111073 20 = true := by
  decide +kernel

theorem closeK8H39B39N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 39 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 39) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
