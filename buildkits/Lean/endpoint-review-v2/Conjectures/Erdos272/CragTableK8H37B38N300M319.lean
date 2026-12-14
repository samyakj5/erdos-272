module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 37 to 38. -/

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


private theorem part_0 : entry 300 319 38 8 8 37 976501 1104502 108332 254000 162811 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 38 8 8 37 976501 1104502 108332 162811 114274 0 4 810331 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 38 8 8 37 976501 1104502 108332 114274 96881 0 5 679423 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 38 8 8 37 976501 1104502 108332 96881 90700 0 6 625849 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 38 8 8 37 976501 1104502 108332 90700 88896 0 6 605663 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 38 8 8 37 976501 1104502 108332 88896 85381 0 6 599643 0 98623 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 38 8 8 37 976501 1104502 108332 85381 77422 0 7 587735 0 49311 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 38 8 8 37 976501 1104502 108332 77422 71510 2 7 559831 0 49311 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 38 8 8 37 976501 1104502 108332 71510 66641 2 7 538162 0 49311 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 38 8 8 37 976501 1104502 108332 66641 61831 2 7 519633 0 49311 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 38 8 8 37 976501 1104502 108332 61831 58023 2 7 500651 0 49311 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 38 8 8 37 976501 1104502 108332 58023 55251 2 7 485094 0 49311 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 38 8 8 37 976501 1104502 108332 55251 53324 2 7 473445 0 49311 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 38 8 8 37 976501 1104502 108332 53324 0 2 7 465174 0 49311 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 77422 0 49311 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.endAt part_15))))))

private theorem part_16 : entry 300 319 38 8 8 37 976501 1104502 108332 85381 82784 0 7 547957 49311 98623 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 38 8 8 37 976501 1104502 108332 82784 78348 2 6 537357 49311 73967 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 38 8 8 37 976501 1104502 108332 78348 74070 2 6 518694 49311 73967 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 38 8 8 37 976501 1104502 108332 74070 70622 2 6 499959 49311 73967 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 38 8 8 37 976501 1104502 108332 70622 67962 2 6 484268 49311 73967 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 38 8 8 37 976501 1104502 108332 67962 65718 2 6 471761 49311 73967 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 38 8 8 37 976501 1104502 108332 65718 63942 2 6 460912 49311 73967 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 38 8 8 37 976501 1104502 108332 63942 62578 2 6 452117 49311 73967 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 38 8 8 37 976501 1104502 108332 62578 57519 2 7 445229 49311 61639 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 38 8 8 37 976501 1104502 108332 57519 54022 2 7 418549 49311 61639 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 38 8 8 37 976501 1104502 108332 54022 0 2 7 398908 49311 61639 = true := by
  decide +kernel

private theorem chain_27 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 57519 49311 61639 :=
  ChainAt.cons part_27 (ChainAt.endAt part_28)

private theorem part_29 : entry 300 319 38 8 8 37 976501 1104502 108332 62578 60654 2 7 426682 61639 73967 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 38 8 8 37 976501 1104502 108332 60654 59098 2 7 415883 61639 73967 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 38 8 8 37 976501 1104502 108332 59098 57860 2 7 406899 61639 73967 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 38 8 8 37 976501 1104502 108332 57860 54639 2 7 399580 61639 67803 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 38 8 8 37 976501 1104502 108332 54639 52645 2 7 379739 61639 67803 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 38 8 8 37 976501 1104502 108332 52645 0 2 7 366804 61639 67803 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 38 8 8 37 976501 1104502 108332 57860 56246 2 7 388046 67803 73967 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 38 8 8 37 976501 1104502 108332 56246 55043 2 7 377691 67803 73967 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 38 8 8 37 976501 1104502 108332 55043 53046 2 7 369740 67803 70885 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 38 8 8 37 976501 1104502 108332 53046 0 2 7 356050 67803 70885 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 38 8 8 37 976501 1104502 108332 55043 53798 2 7 363056 70885 73967 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 38 8 8 37 976501 1104502 108332 53798 52883 2 7 354303 70885 73967 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 38 8 8 37 976501 1104502 108332 52883 0 2 7 347691 70885 73967 = true := by
  decide +kernel

private theorem chain_38 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 55043 67803 73967 :=
  ChainAt.split (mid:=70885) (ChainAt.cons part_39 (ChainAt.endAt part_40)) (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.endAt part_43)))

private theorem chain_32 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 57860 61639 73967 :=
  ChainAt.split (mid:=67803) (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.endAt part_35))) (ChainAt.cons part_36 (ChainAt.cons part_37 (chain_38)))

private theorem chain_30 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 60654 61639 73967 :=
  ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32))

private theorem chain_25 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 62578 49311 73967 :=
  ChainAt.split (mid:=61639) (ChainAt.cons part_26 (chain_27)) (ChainAt.cons part_29 (chain_30))

private theorem part_44 : entry 300 319 38 8 8 37 976501 1104502 108332 82784 80810 0 7 511667 73967 98623 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 38 8 8 37 976501 1104502 108332 80810 79162 2 7 502480 73967 98623 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 38 8 8 37 976501 1104502 108332 79162 77930 2 7 494656 73967 98623 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 38 8 8 37 976501 1104502 108332 77930 76494 2 7 488710 73967 98623 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 38 8 8 37 976501 1104502 108332 76494 72975 2 7 481669 73967 86295 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 38 8 8 37 976501 1104502 108332 72975 69597 2 7 463872 73967 86295 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 38 8 8 37 976501 1104502 108332 69597 66807 2 7 445982 73967 86295 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 38 8 8 37 976501 1104502 108332 66807 64656 2 7 430523 73967 86295 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 38 8 8 37 976501 1104502 108332 64656 62958 2 7 418126 73967 86295 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 38 8 8 37 976501 1104502 108332 62958 61569 2 7 408012 73967 86295 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 38 8 8 37 976501 1104502 108332 61569 59275 2 7 399502 73967 80131 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 38 8 8 37 976501 1104502 108332 59275 57669 2 7 384933 73967 80131 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 38 8 8 37 976501 1104502 108332 57669 56013 2 7 374308 73967 77049 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 38 8 8 37 976501 1104502 108332 56013 54803 2 7 362940 73967 77049 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 38 8 8 37 976501 1104502 108332 54803 53833 2 7 354338 73967 77049 = true := by
  decide +kernel

private theorem part_62 : entry 300 319 38 8 8 37 976501 1104502 108332 53833 53187 2 7 347244 73967 77049 = true := by
  decide +kernel

private theorem part_63 : entry 300 319 38 8 8 37 976501 1104502 108332 53187 0 2 7 342415 73967 77049 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 38 8 8 37 976501 1104502 108332 57669 56106 2 7 367637 77049 80131 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 38 8 8 37 976501 1104502 108332 56106 54961 2 7 356540 77049 80131 = true := by
  decide +kernel

private theorem part_66 : entry 300 319 38 8 8 37 976501 1104502 108332 54961 54184 2 7 348119 77049 80131 = true := by
  decide +kernel

private theorem part_67 : entry 300 319 38 8 8 37 976501 1104502 108332 54184 53574 2 7 342251 77049 80131 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 38 8 8 37 976501 1104502 108332 53574 0 2 7 337550 77049 80131 = true := by
  decide +kernel

private theorem chain_58 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 57669 73967 80131 :=
  ChainAt.split (mid:=77049) (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.endAt part_63))))) (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.endAt part_68)))))

private theorem part_69 : entry 300 319 38 8 8 37 976501 1104502 108332 61569 59776 2 7 387497 80131 86295 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 38 8 8 37 976501 1104502 108332 59776 58478 2 7 375464 80131 86295 = true := by
  decide +kernel

private theorem part_72 : entry 300 319 38 8 8 37 976501 1104502 108332 58478 56890 2 7 366434 80131 83213 = true := by
  decide +kernel

private theorem part_73 : entry 300 319 38 8 8 37 976501 1104502 108332 56890 55683 2 7 354978 80131 83213 = true := by
  decide +kernel

private theorem part_74 : entry 300 319 38 8 8 37 976501 1104502 108332 55683 54756 2 7 345936 80131 83213 = true := by
  decide +kernel

private theorem part_75 : entry 300 319 38 8 8 37 976501 1104502 108332 54756 54158 2 7 338775 80131 83213 = true := by
  decide +kernel

private theorem part_76 : entry 300 319 38 8 8 37 976501 1104502 108332 54158 53743 2 7 334047 80131 83213 = true := by
  decide +kernel

private theorem part_77 : entry 300 319 38 8 8 37 976501 1104502 108332 53743 0 2 7 330712 80131 83213 = true := by
  decide +kernel

private theorem chain_76 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 54158 80131 83213 :=
  ChainAt.cons part_76 (ChainAt.endAt part_77)

private theorem part_78 : entry 300 319 38 8 8 37 976501 1104502 108332 58478 57026 2 7 359330 83213 86295 = true := by
  decide +kernel

private theorem part_79 : entry 300 319 38 8 8 37 976501 1104502 108332 57026 56047 2 7 348468 83213 86295 = true := by
  decide +kernel

private theorem part_80 : entry 300 319 38 8 8 37 976501 1104502 108332 56047 55268 2 7 340883 83213 86295 = true := by
  decide +kernel

private theorem part_81 : entry 300 319 38 8 8 37 976501 1104502 108332 55268 54714 2 7 334681 83213 86295 = true := by
  decide +kernel

private theorem part_82 : entry 300 319 38 8 8 37 976501 1104502 108332 54714 54268 2 7 330175 83213 86295 = true := by
  decide +kernel

private theorem part_83 : entry 300 319 38 8 8 37 976501 1104502 108332 54268 0 2 7 326486 83213 86295 = true := by
  decide +kernel

private theorem chain_82 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 54714 83213 86295 :=
  ChainAt.cons part_82 (ChainAt.endAt part_83)

private theorem chain_71 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 58478 80131 86295 :=
  ChainAt.split (mid:=83213) (ChainAt.cons part_72 (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (chain_76))))) (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (chain_82)))))

private theorem chain_55 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 61569 73967 86295 :=
  ChainAt.split (mid:=80131) (ChainAt.cons part_56 (ChainAt.cons part_57 (chain_58))) (ChainAt.cons part_69 (ChainAt.cons part_70 (chain_71)))

private theorem chain_53 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 64656 73967 86295 :=
  ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55))

private theorem part_84 : entry 300 319 38 8 8 37 976501 1104502 108332 76494 73219 2 7 464907 86295 98623 = true := by
  decide +kernel

private theorem part_85 : entry 300 319 38 8 8 37 976501 1104502 108332 73219 70522 2 7 447027 86295 98623 = true := by
  decide +kernel

private theorem part_86 : entry 300 319 38 8 8 37 976501 1104502 108332 70522 68221 2 7 431601 86295 98623 = true := by
  decide +kernel

private theorem part_87 : entry 300 319 38 8 8 37 976501 1104502 108332 68221 66401 2 7 417868 86295 98623 = true := by
  decide +kernel

private theorem part_88 : entry 300 319 38 8 8 37 976501 1104502 108332 66401 64953 2 7 406585 86295 98623 = true := by
  decide +kernel

private theorem part_90 : entry 300 319 38 8 8 37 976501 1104502 108332 64953 62654 2 7 397312 86295 92459 = true := by
  decide +kernel

private theorem part_91 : entry 300 319 38 8 8 37 976501 1104502 108332 62654 60978 2 7 381987 86295 92459 = true := by
  decide +kernel

private theorem part_92 : entry 300 319 38 8 8 37 976501 1104502 108332 60978 59609 2 7 370287 86295 92459 = true := by
  decide +kernel

private theorem part_94 : entry 300 319 38 8 8 37 976501 1104502 108332 59609 58194 2 7 360356 86295 89377 = true := by
  decide +kernel

private theorem part_95 : entry 300 319 38 8 8 37 976501 1104502 108332 58194 57081 2 7 349693 86295 89377 = true := by
  decide +kernel

private theorem part_96 : entry 300 319 38 8 8 37 976501 1104502 108332 57081 56174 2 7 340987 86295 89377 = true := by
  decide +kernel

private theorem part_97 : entry 300 319 38 8 8 37 976501 1104502 108332 56174 55619 2 7 333664 86295 89377 = true := by
  decide +kernel

private theorem part_98 : entry 300 319 38 8 8 37 976501 1104502 108332 55619 55053 2 7 329072 86295 89377 = true := by
  decide +kernel

private theorem part_99 : entry 300 319 38 8 8 37 976501 1104502 108332 55053 54650 2 7 324297 86295 89377 = true := by
  decide +kernel

private theorem part_100 : entry 300 319 38 8 8 37 976501 1104502 108332 54650 0 2 7 320837 86295 89377 = true := by
  decide +kernel

private theorem chain_98 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 55619 86295 89377 :=
  ChainAt.cons part_98 (ChainAt.cons part_99 (ChainAt.endAt part_100))

private theorem part_101 : entry 300 319 38 8 8 37 976501 1104502 108332 59609 58272 2 7 352847 89377 92459 = true := by
  decide +kernel

private theorem part_102 : entry 300 319 38 8 8 37 976501 1104502 108332 58272 57238 2 7 342356 89377 92459 = true := by
  decide +kernel

private theorem part_103 : entry 300 319 38 8 8 37 976501 1104502 108332 57238 56476 2 7 333930 89377 92459 = true := by
  decide +kernel

private theorem part_104 : entry 300 319 38 8 8 37 976501 1104502 108332 56476 55910 2 7 327527 89377 92459 = true := by
  decide +kernel

private theorem part_105 : entry 300 319 38 8 8 37 976501 1104502 108332 55910 55506 2 7 322656 89377 92459 = true := by
  decide +kernel

private theorem part_106 : entry 300 319 38 8 8 37 976501 1104502 108332 55506 55081 2 7 319114 89377 92459 = true := by
  decide +kernel

private theorem part_107 : entry 300 319 38 8 8 37 976501 1104502 108332 55081 0 2 7 315328 89377 92459 = true := by
  decide +kernel

private theorem chain_105 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 55910 89377 92459 :=
  ChainAt.cons part_105 (ChainAt.cons part_106 (ChainAt.endAt part_107))

private theorem chain_93 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 59609 86295 92459 :=
  ChainAt.split (mid:=89377) (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (chain_98))))) (ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (chain_105)))))

private theorem part_108 : entry 300 319 38 8 8 37 976501 1104502 108332 64953 62989 2 7 384658 92459 98623 = true := by
  decide +kernel

private theorem part_109 : entry 300 319 38 8 8 37 976501 1104502 108332 62989 61515 2 7 370724 92459 98623 = true := by
  decide +kernel

private theorem part_110 : entry 300 319 38 8 8 37 976501 1104502 108332 61515 60242 2 7 359783 92459 98623 = true := by
  decide +kernel

private theorem part_112 : entry 300 319 38 8 8 37 976501 1104502 108332 60242 58839 2 7 349956 92459 95541 = true := by
  decide +kernel

private theorem part_113 : entry 300 319 38 8 8 37 976501 1104502 108332 58839 57810 2 7 338665 92459 95541 = true := by
  decide +kernel

private theorem part_114 : entry 300 319 38 8 8 37 976501 1104502 108332 57810 57007 2 7 330038 92459 95541 = true := by
  decide +kernel

private theorem part_115 : entry 300 319 38 8 8 37 976501 1104502 108332 57007 56417 2 7 323079 92459 95541 = true := by
  decide +kernel

private theorem part_116 : entry 300 319 38 8 8 37 976501 1104502 108332 56417 55958 2 7 317827 92459 95541 = true := by
  decide +kernel

private theorem part_117 : entry 300 319 38 8 8 37 976501 1104502 108332 55958 55650 2 7 313653 92459 95541 = true := by
  decide +kernel

private theorem part_118 : entry 300 319 38 8 8 37 976501 1104502 108332 55650 55354 2 7 310807 92459 95541 = true := by
  decide +kernel

private theorem part_119 : entry 300 319 38 8 8 37 976501 1104502 108332 55354 0 2 7 308036 92459 95541 = true := by
  decide +kernel

private theorem chain_116 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 56417 92459 95541 :=
  ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (ChainAt.endAt part_119)))

private theorem part_120 : entry 300 319 38 8 8 37 976501 1104502 108332 60242 58942 2 7 341804 95541 98623 = true := by
  decide +kernel

private theorem part_121 : entry 300 319 38 8 8 37 976501 1104502 108332 58942 57943 2 7 330854 95541 98623 = true := by
  decide +kernel

private theorem part_122 : entry 300 319 38 8 8 37 976501 1104502 108332 57943 57281 2 7 322075 95541 98623 = true := by
  decide +kernel

private theorem part_123 : entry 300 319 38 8 8 37 976501 1104502 108332 57281 56691 2 7 316062 95541 98623 = true := by
  decide +kernel

private theorem part_124 : entry 300 319 38 8 8 37 976501 1104502 108332 56691 56306 2 7 310559 95541 98623 = true := by
  decide +kernel

private theorem part_125 : entry 300 319 38 8 8 37 976501 1104502 108332 56306 56082 2 7 306890 95541 98623 = true := by
  decide +kernel

private theorem part_126 : entry 300 319 38 8 8 37 976501 1104502 108332 56082 55805 2 7 304725 95541 98623 = true := by
  decide +kernel

private theorem part_127 : entry 300 319 38 8 8 37 976501 1104502 108332 55805 0 2 7 302016 95541 98623 = true := by
  decide +kernel

private theorem chain_124 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 56691 95541 98623 :=
  ChainAt.cons part_124 (ChainAt.cons part_125 (ChainAt.cons part_126 (ChainAt.endAt part_127)))

private theorem chain_111 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 60242 92459 98623 :=
  ChainAt.split (mid:=95541) (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (chain_116))))) (ChainAt.cons part_120 (ChainAt.cons part_121 (ChainAt.cons part_122 (ChainAt.cons part_123 (chain_124)))))

private theorem chain_89 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 64953 86295 98623 :=
  ChainAt.split (mid:=92459) (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (chain_93)))) (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (chain_111))))

private theorem chain_88 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 66401 86295 98623 :=
  ChainAt.cons part_88 (chain_89)

private theorem chain_48 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 76494 73967 98623 :=
  ChainAt.split (mid:=86295) (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (chain_53))))) (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (ChainAt.cons part_87 (chain_88)))))

private theorem chain_17 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 82784 49311 98623 :=
  ChainAt.split (mid:=73967) (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25)))))))) (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (chain_48)))))

private theorem chain_7 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 85381 0 98623 :=
  ChainAt.split (mid:=49311) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_16 (chain_17))

private theorem part_128 : entry 300 319 38 8 8 37 976501 1104502 108332 88896 84003 0 7 511914 98623 1000000 = true := by
  decide +kernel

private theorem part_129 : entry 300 319 38 8 8 37 976501 1104502 108332 84003 82187 0 7 487305 98623 1000000 = true := by
  decide +kernel

private theorem part_131 : entry 300 319 38 8 8 37 976501 1104502 108332 82187 80033 0 7 477761 98623 139662 = true := by
  decide +kernel

private theorem part_133 : entry 300 319 38 8 8 37 976501 1104502 108332 80033 78091 2 7 466117 98623 119142 = true := by
  decide +kernel

private theorem part_134 : entry 300 319 38 8 8 37 976501 1104502 108332 78091 76607 2 7 455291 98623 119142 = true := by
  decide +kernel

private theorem part_135 : entry 300 319 38 8 8 37 976501 1104502 108332 76607 75140 2 7 446789 98623 119142 = true := by
  decide +kernel

private theorem part_136 : entry 300 319 38 8 8 37 976501 1104502 108332 75140 73825 2 7 438172 98623 119142 = true := by
  decide +kernel

private theorem part_138 : entry 300 319 38 8 8 37 976501 1104502 108332 73825 70864 2 7 430257 98623 108882 = true := by
  decide +kernel

private theorem part_139 : entry 300 319 38 8 8 37 976501 1104502 108332 70864 68249 2 7 411694 98623 108882 = true := by
  decide +kernel

private theorem part_140 : entry 300 319 38 8 8 37 976501 1104502 108332 68249 66217 2 7 394321 98623 108882 = true := by
  decide +kernel

private theorem part_141 : entry 300 319 38 8 8 37 976501 1104502 108332 66217 64667 2 7 380073 98623 108882 = true := by
  decide +kernel

private theorem part_143 : entry 300 319 38 8 8 37 976501 1104502 108332 64667 62560 2 7 368694 98623 103752 = true := by
  decide +kernel

private theorem part_144 : entry 300 319 38 8 8 37 976501 1104502 108332 62560 60876 2 7 352398 98623 103752 = true := by
  decide +kernel

private theorem part_145 : entry 300 319 38 8 8 37 976501 1104502 108332 60876 59567 2 7 338568 98623 103752 = true := by
  decide +kernel

private theorem part_147 : entry 300 319 38 8 8 37 976501 1104502 108332 59567 58135 2 7 327232 98623 101187 = true := by
  decide +kernel

private theorem part_148 : entry 300 319 38 8 8 37 976501 1104502 108332 58135 57017 2 7 314138 98623 101187 = true := by
  decide +kernel

private theorem part_149 : entry 300 319 38 8 8 37 976501 1104502 108332 57017 0 2 7 303324 98623 101187 = true := by
  decide +kernel

private theorem part_150 : entry 300 319 38 8 8 37 976501 1104502 108332 59567 57749 2 7 319307 101187 103752 = true := by
  decide +kernel

private theorem part_151 : entry 300 319 38 8 8 37 976501 1104502 108332 57749 0 2 7 301653 101187 103752 = true := by
  decide +kernel

private theorem chain_146 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 59567 98623 103752 :=
  ChainAt.split (mid:=101187) (ChainAt.cons part_147 (ChainAt.cons part_148 (ChainAt.endAt part_149))) (ChainAt.cons part_150 (ChainAt.endAt part_151))

private theorem part_152 : entry 300 319 38 8 8 37 976501 1104502 108332 64667 61784 2 7 355941 103752 108882 = true := by
  decide +kernel

private theorem part_153 : entry 300 319 38 8 8 37 976501 1104502 108332 61784 59407 2 7 331578 103752 108882 = true := by
  decide +kernel

private theorem part_154 : entry 300 319 38 8 8 37 976501 1104502 108332 59407 0 2 7 309295 103752 108882 = true := by
  decide +kernel

private theorem chain_142 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 64667 98623 108882 :=
  ChainAt.split (mid:=103752) (ChainAt.cons part_143 (ChainAt.cons part_144 (ChainAt.cons part_145 (chain_146)))) (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.endAt part_154)))

private theorem chain_141 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 66217 98623 108882 :=
  ChainAt.cons part_141 (chain_142)

private theorem part_155 : entry 300 319 38 8 8 37 976501 1104502 108332 73825 69869 2 7 411200 108882 119142 = true := by
  decide +kernel

private theorem part_156 : entry 300 319 38 8 8 37 976501 1104502 108332 69869 66618 2 7 383449 108882 119142 = true := by
  decide +kernel

private theorem part_157 : entry 300 319 38 8 8 37 976501 1104502 108332 66618 64050 2 7 358313 108882 119142 = true := by
  decide +kernel

private theorem part_158 : entry 300 319 38 8 8 37 976501 1104502 108332 64050 62030 2 7 336474 108882 119142 = true := by
  decide +kernel

private theorem part_159 : entry 300 319 38 8 8 37 976501 1104502 108332 62030 60369 2 7 317670 108882 119142 = true := by
  decide +kernel

private theorem part_160 : entry 300 319 38 8 8 37 976501 1104502 108332 60369 0 2 7 300809 108882 119142 = true := by
  decide +kernel

private theorem chain_158 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 64050 108882 119142 :=
  ChainAt.cons part_158 (ChainAt.cons part_159 (ChainAt.endAt part_160))

private theorem chain_137 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 73825 98623 119142 :=
  ChainAt.split (mid:=108882) (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (chain_141)))) (ChainAt.cons part_155 (ChainAt.cons part_156 (ChainAt.cons part_157 (chain_158))))

private theorem part_161 : entry 300 319 38 8 8 37 976501 1104502 108332 80033 76025 0 7 432384 119142 139662 = true := by
  decide +kernel

private theorem part_162 : entry 300 319 38 8 8 37 976501 1104502 108332 76025 73358 2 7 405338 119142 139662 = true := by
  decide +kernel

private theorem part_163 : entry 300 319 38 8 8 37 976501 1104502 108332 73358 70979 2 7 385807 119142 139662 = true := by
  decide +kernel

private theorem part_164 : entry 300 319 38 8 8 37 976501 1104502 108332 70979 69096 2 7 367072 119142 139662 = true := by
  decide +kernel

private theorem part_165 : entry 300 319 38 8 8 37 976501 1104502 108332 69096 67564 2 7 351157 119142 139662 = true := by
  decide +kernel

private theorem part_166 : entry 300 319 38 8 8 37 976501 1104502 108332 67564 66302 2 7 337341 119142 139662 = true := by
  decide +kernel

private theorem part_168 : entry 300 319 38 8 8 37 976501 1104502 108332 66302 63366 2 7 325254 119142 129402 = true := by
  decide +kernel

private theorem part_169 : entry 300 319 38 8 8 37 976501 1104502 108332 63366 0 2 7 293867 119142 129402 = true := by
  decide +kernel

private theorem part_170 : entry 300 319 38 8 8 37 976501 1104502 108332 66302 63527 2 7 284884 129402 139662 = true := by
  decide +kernel

private theorem part_171 : entry 300 319 38 8 8 37 976501 1104502 108332 63527 0 2 7 242504 129402 139662 = true := by
  decide +kernel

private theorem chain_167 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 66302 119142 139662 :=
  ChainAt.split (mid:=129402) (ChainAt.cons part_168 (ChainAt.endAt part_169)) (ChainAt.cons part_170 (ChainAt.endAt part_171))

private theorem chain_132 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 80033 98623 139662 :=
  ChainAt.split (mid:=119142) (ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (chain_137))))) (ChainAt.cons part_161 (ChainAt.cons part_162 (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (chain_167)))))))

private theorem chain_131 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 82187 98623 139662 :=
  ChainAt.cons part_131 (chain_132)

private theorem part_172 : entry 300 319 38 8 8 37 976501 1104502 108332 82187 76351 0 7 405541 139662 1000000 = true := by
  decide +kernel

private theorem part_173 : entry 300 319 38 8 8 37 976501 1104502 108332 76351 73742 0 7 356504 139662 1000000 = true := by
  decide +kernel

private theorem part_174 : entry 300 319 38 8 8 37 976501 1104502 108332 73742 71887 2 7 330478 139662 1000000 = true := by
  decide +kernel

private theorem part_175 : entry 300 319 38 8 8 37 976501 1104502 108332 71887 69563 2 7 309518 139662 1000000 = true := by
  decide +kernel

private theorem part_176 : entry 300 319 38 8 8 37 976501 1104502 108332 69563 66385 2 7 278766 139662 1000000 = true := by
  decide +kernel

private theorem part_177 : entry 300 319 38 8 8 37 976501 1104502 108332 66385 0 2 7 218637 139662 1000000 = true := by
  decide +kernel

private theorem chain_172 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 82187 139662 1000000 :=
  ChainAt.cons part_172 (ChainAt.cons part_173 (ChainAt.cons part_174 (ChainAt.cons part_175 (ChainAt.cons part_176 (ChainAt.endAt part_177)))))

private theorem chain_130 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 82187 98623 1000000 :=
  ChainAt.split (mid:=139662) (chain_131) (chain_172)

private theorem chain_5 : ChainAt 300 319 38 8 8 37 976501 1104502 108332 88896 0 1000000 :=
  ChainAt.split (mid:=98623) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_128 (ChainAt.cons part_129 (chain_130)))

private theorem covered : Covers 300 319 38 8 8 37 976501 1104502 108332 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 38 37 976501 1104502 108332 20 = true := by
  decide +kernel

theorem closeK8H37B38N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 37 ≤ B.card) (hu : B.card ≤ 38) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 37) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
