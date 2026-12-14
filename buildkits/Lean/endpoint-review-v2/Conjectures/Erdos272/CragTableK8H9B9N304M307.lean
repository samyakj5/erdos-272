module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 307, with avoiders of sizes 8 to 8 and 9 to 9. -/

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


private theorem part_1 : entry 304 307 9 8 8 9 1065727 1004453 25485 254000 239955 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 304 307 9 8 8 9 1065727 1004453 25485 239955 235869 0 2 983039 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 304 307 9 8 8 9 1065727 1004453 25485 235869 217452 0 2 974661 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 304 307 9 8 8 9 1065727 1004453 25485 217452 206619 0 2 935969 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 304 307 9 8 8 9 1065727 1004453 25485 206619 201058 0 2 912442 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 304 307 9 8 8 9 1065727 1004453 25485 201058 198256 0 2 900124 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 304 307 9 8 8 9 1065727 1004453 25485 198256 196069 0 2 893853 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 304 307 9 8 8 9 1065727 1004453 25485 196069 184902 0 2 888928 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 304 307 9 8 8 9 1065727 1004453 25485 184902 176466 0 2 863339 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 304 307 9 8 8 9 1065727 1004453 25485 176466 171496 0 2 843492 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 304 307 9 8 8 9 1065727 1004453 25485 171496 167101 0 2 831576 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 304 307 9 8 8 9 1065727 1004453 25485 167101 163075 0 2 820894 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 304 307 9 8 8 9 1065727 1004453 25485 163075 159702 0 2 810985 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 304 307 9 8 8 9 1065727 1004453 25485 159702 156564 0 2 802589 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 304 307 9 8 8 9 1065727 1004453 25485 156564 154763 0 2 794698 0 125000 = true := by
  decide +kernel

private theorem part_19 : entry 304 307 9 8 8 9 1065727 1004453 25485 154763 141120 0 2 790133 0 62500 = true := by
  decide +kernel

private theorem part_20 : entry 304 307 9 8 8 9 1065727 1004453 25485 141120 128360 0 2 754653 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 304 307 9 8 8 9 1065727 1004453 25485 128360 116199 0 2 719882 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 304 307 9 8 8 9 1065727 1004453 25485 116199 101364 0 2 685094 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 304 307 9 8 8 9 1065727 1004453 25485 101364 86850 0 2 640089 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 304 307 9 8 8 9 1065727 1004453 25485 86850 75574 0 2 592741 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 304 307 9 8 8 9 1065727 1004453 25485 75574 67948 0 2 553149 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 304 307 9 8 8 9 1065727 1004453 25485 67948 63150 0 2 524671 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 304 307 9 8 8 9 1065727 1004453 25485 63150 60523 0 2 505928 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 304 307 9 8 8 9 1065727 1004453 25485 60523 58991 0 2 495363 0 62500 = true := by
  decide +kernel

private theorem part_30 : entry 304 307 9 8 8 9 1065727 1004453 25485 58991 52813 0 2 489096 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 304 307 9 8 8 9 1065727 1004453 25485 52813 49655 0 2 462956 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 304 307 9 8 8 9 1065727 1004453 25485 49655 48126 0 2 449003 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 304 307 9 8 8 9 1065727 1004453 25485 48126 42972 0 2 442087 0 15625 = true := by
  decide +kernel

private theorem part_35 : entry 304 307 9 8 8 9 1065727 1004453 25485 42972 40684 0 2 417928 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 304 307 9 8 8 9 1065727 1004453 25485 40684 35568 0 3 406740 0 7812 = true := by
  decide +kernel

private theorem part_38 : entry 304 307 9 8 8 9 1065727 1004453 25485 35568 30980 0 3 380524 0 7812 = true := by
  decide +kernel

private theorem part_39 : entry 304 307 9 8 8 9 1065727 1004453 25485 30980 26985 0 3 355357 0 7812 = true := by
  decide +kernel

private theorem part_40 : entry 304 307 9 8 8 9 1065727 1004453 25485 26985 23011 2 3 331877 0 7812 = true := by
  decide +kernel

private theorem part_41 : entry 304 307 9 8 8 9 1065727 1004453 25485 23011 18200 2 3 306722 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 304 307 9 8 8 9 1065727 1004453 25485 18200 13089 2 3 273149 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 304 307 9 8 8 9 1065727 1004453 25485 13089 7965 2 3 232149 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 304 307 9 8 8 9 1065727 1004453 25485 7965 2692 2 3 181828 0 7812 = true := by
  decide +kernel

private theorem part_45 : entry 304 307 9 8 8 9 1065727 1004453 25485 2692 0 2 3 107103 0 7812 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 30980 0 7812 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.endAt part_45))))))

private theorem part_46 : entry 304 307 9 8 8 9 1065727 1004453 25485 40684 38697 0 3 394778 7812 15625 = true := by
  decide +kernel

private theorem part_47 : entry 304 307 9 8 8 9 1065727 1004453 25485 38697 36599 0 3 384275 7812 15625 = true := by
  decide +kernel

private theorem part_48 : entry 304 307 9 8 8 9 1065727 1004453 25485 36599 34813 0 3 372855 7812 15625 = true := by
  decide +kernel

private theorem part_49 : entry 304 307 9 8 8 9 1065727 1004453 25485 34813 32885 0 3 362841 7812 15625 = true := by
  decide +kernel

private theorem part_50 : entry 304 307 9 8 8 9 1065727 1004453 25485 32885 31287 0 3 351701 7812 15625 = true := by
  decide +kernel

private theorem part_51 : entry 304 307 9 8 8 9 1065727 1004453 25485 31287 29649 0 3 342183 7812 15625 = true := by
  decide +kernel

private theorem part_52 : entry 304 307 9 8 8 9 1065727 1004453 25485 29649 28237 0 3 332134 7812 15625 = true := by
  decide +kernel

private theorem part_53 : entry 304 307 9 8 8 9 1065727 1004453 25485 28237 26842 0 3 323212 7812 15625 = true := by
  decide +kernel

private theorem part_54 : entry 304 307 9 8 8 9 1065727 1004453 25485 26842 25624 0 3 314140 7812 15625 = true := by
  decide +kernel

private theorem part_56 : entry 304 307 9 8 8 9 1065727 1004453 25485 25624 23280 2 3 305991 7812 11718 = true := by
  decide +kernel

private theorem part_57 : entry 304 307 9 8 8 9 1065727 1004453 25485 23280 20557 2 3 289637 7812 11718 = true := by
  decide +kernel

private theorem part_58 : entry 304 307 9 8 8 9 1065727 1004453 25485 20557 17232 2 3 269342 7812 11718 = true := by
  decide +kernel

private theorem part_59 : entry 304 307 9 8 8 9 1065727 1004453 25485 17232 13548 2 3 242155 7812 11718 = true := by
  decide +kernel

private theorem part_60 : entry 304 307 9 8 8 9 1065727 1004453 25485 13548 9426 2 3 207689 7812 11718 = true := by
  decide +kernel

private theorem part_61 : entry 304 307 9 8 8 9 1065727 1004453 25485 9426 4695 2 3 159945 7812 11718 = true := by
  decide +kernel

private theorem part_62 : entry 304 307 9 8 8 9 1065727 1004453 25485 4695 0 2 3 67865 7812 11718 = true := by
  decide +kernel

private theorem chain_58 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 20557 7812 11718 :=
  ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.endAt part_62))))

private theorem part_63 : entry 304 307 9 8 8 9 1065727 1004453 25485 25624 23902 0 3 296473 11718 15625 = true := by
  decide +kernel

private theorem part_64 : entry 304 307 9 8 8 9 1065727 1004453 25485 23902 21758 2 3 283956 11718 15625 = true := by
  decide +kernel

private theorem part_65 : entry 304 307 9 8 8 9 1065727 1004453 25485 21758 19161 2 3 267507 11718 15625 = true := by
  decide +kernel

private theorem part_66 : entry 304 307 9 8 8 9 1065727 1004453 25485 19161 16235 2 3 246019 11718 15625 = true := by
  decide +kernel

private theorem part_67 : entry 304 307 9 8 8 9 1065727 1004453 25485 16235 12833 2 3 219115 11718 15625 = true := by
  decide +kernel

private theorem part_68 : entry 304 307 9 8 8 9 1065727 1004453 25485 12833 8883 2 3 182484 11718 15625 = true := by
  decide +kernel

private theorem part_69 : entry 304 307 9 8 8 9 1065727 1004453 25485 8883 4027 2 3 125657 11718 15625 = true := by
  decide +kernel

private theorem chain_70 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 4027 11718 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 4027) < 11718)

private theorem chain_65 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 21758 11718 15625 :=
  ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (chain_70)))))

private theorem chain_55 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 25624 7812 15625 :=
  ChainAt.split (mid:=11718) (ChainAt.cons part_56 (ChainAt.cons part_57 (chain_58))) (ChainAt.cons part_63 (ChainAt.cons part_64 (chain_65)))

private theorem chain_48 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 36599 7812 15625 :=
  ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55)))))))

private theorem chain_36 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 40684 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))) (ChainAt.cons part_46 (ChainAt.cons part_47 (chain_48)))

private theorem part_71 : entry 304 307 9 8 8 9 1065727 1004453 25485 48126 46617 0 2 420828 15625 31250 = true := by
  decide +kernel

private theorem part_73 : entry 304 307 9 8 8 9 1065727 1004453 25485 46617 44920 0 2 413246 15625 23437 = true := by
  decide +kernel

private theorem part_74 : entry 304 307 9 8 8 9 1065727 1004453 25485 44920 43050 0 3 404542 15625 23437 = true := by
  decide +kernel

private theorem part_75 : entry 304 307 9 8 8 9 1065727 1004453 25485 43050 41327 0 3 394718 15625 23437 = true := by
  decide +kernel

private theorem part_76 : entry 304 307 9 8 8 9 1065727 1004453 25485 41327 39458 0 3 385432 15625 23437 = true := by
  decide +kernel

private theorem part_77 : entry 304 307 9 8 8 9 1065727 1004453 25485 39458 37803 0 3 375086 15625 23437 = true := by
  decide +kernel

private theorem part_78 : entry 304 307 9 8 8 9 1065727 1004453 25485 37803 35979 0 3 365667 15625 23437 = true := by
  decide +kernel

private theorem part_79 : entry 304 307 9 8 8 9 1065727 1004453 25485 35979 34378 0 3 354981 15625 23437 = true := by
  decide +kernel

private theorem part_80 : entry 304 307 9 8 8 9 1065727 1004453 25485 34378 32660 0 3 345312 15625 23437 = true := by
  decide +kernel

private theorem part_81 : entry 304 307 9 8 8 9 1065727 1004453 25485 32660 31267 0 3 334608 15625 23437 = true := by
  decide +kernel

private theorem part_82 : entry 304 307 9 8 8 9 1065727 1004453 25485 31267 29825 0 3 325655 15625 23437 = true := by
  decide +kernel

private theorem part_83 : entry 304 307 9 8 8 9 1065727 1004453 25485 29825 28567 0 3 316103 15625 23437 = true := by
  decide +kernel

private theorem part_84 : entry 304 307 9 8 8 9 1065727 1004453 25485 28567 27259 0 3 307511 15625 23437 = true := by
  decide +kernel

private theorem part_86 : entry 304 307 9 8 8 9 1065727 1004453 25485 27259 25332 0 3 298298 15625 19531 = true := by
  decide +kernel

private theorem part_87 : entry 304 307 9 8 8 9 1065727 1004453 25485 25332 23481 0 3 284143 15625 19531 = true := by
  decide +kernel

private theorem part_88 : entry 304 307 9 8 8 9 1065727 1004453 25485 23481 21829 2 3 269794 15625 19531 = true := by
  decide +kernel

private theorem part_89 : entry 304 307 9 8 8 9 1065727 1004453 25485 21829 19794 2 3 256257 15625 19531 = true := by
  decide +kernel

private theorem part_90 : entry 304 307 9 8 8 9 1065727 1004453 25485 19794 17387 2 3 238436 15625 19531 = true := by
  decide +kernel

private theorem part_91 : entry 304 307 9 8 8 9 1065727 1004453 25485 17387 14518 2 3 215281 15625 19531 = true := by
  decide +kernel

private theorem part_92 : entry 304 307 9 8 8 9 1065727 1004453 25485 14518 11077 2 3 183477 15625 19531 = true := by
  decide +kernel

private theorem part_93 : entry 304 307 9 8 8 9 1065727 1004453 25485 11077 6681 2 3 134294 15625 19531 = true := by
  decide +kernel

private theorem chain_94 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 6681 15625 19531 :=
  ChainAt.close (by decide +kernel : min 19531 (Maple.exteriorCost 6681) < 15625)

private theorem chain_86 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 27259 15625 19531 :=
  ChainAt.cons part_86 (ChainAt.cons part_87 (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (chain_94))))))))

private theorem part_95 : entry 304 307 9 8 8 9 1065727 1004453 25485 27259 24232 0 3 288112 19531 23437 = true := by
  decide +kernel

private theorem part_96 : entry 304 307 9 8 8 9 1065727 1004453 25485 24232 21530 0 3 264211 19531 23437 = true := by
  decide +kernel

private theorem part_97 : entry 304 307 9 8 8 9 1065727 1004453 25485 21530 18809 2 3 240672 19531 23437 = true := by
  decide +kernel

private theorem part_98 : entry 304 307 9 8 8 9 1065727 1004453 25485 18809 15530 2 3 214060 19531 23437 = true := by
  decide +kernel

private theorem part_99 : entry 304 307 9 8 8 9 1065727 1004453 25485 15530 11370 2 3 175965 19531 23437 = true := by
  decide +kernel

private theorem part_100 : entry 304 307 9 8 8 9 1065727 1004453 25485 11370 5487 2 3 105324 19531 23437 = true := by
  decide +kernel

private theorem chain_101 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 5487 19531 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 5487) < 19531)

private theorem chain_95 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 27259 19531 23437 :=
  ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (ChainAt.cons part_98 (ChainAt.cons part_99 (ChainAt.cons part_100 (chain_101))))))

private theorem chain_85 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 27259 15625 23437 :=
  ChainAt.split (mid:=19531) (chain_86) (chain_95)

private theorem chain_76 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 41327 15625 23437 :=
  ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (chain_85)))))))))

private theorem part_102 : entry 304 307 9 8 8 9 1065727 1004453 25485 46617 44405 0 3 401129 23437 31250 = true := by
  decide +kernel

private theorem part_103 : entry 304 307 9 8 8 9 1065727 1004453 25485 44405 42286 0 3 389118 23437 31250 = true := by
  decide +kernel

private theorem part_104 : entry 304 307 9 8 8 9 1065727 1004453 25485 42286 39951 0 3 377227 23437 31250 = true := by
  decide +kernel

private theorem part_105 : entry 304 307 9 8 8 9 1065727 1004453 25485 39951 37401 0 3 363638 23437 31250 = true := by
  decide +kernel

private theorem part_106 : entry 304 307 9 8 8 9 1065727 1004453 25485 37401 34649 0 3 348142 23437 31250 = true := by
  decide +kernel

private theorem part_107 : entry 304 307 9 8 8 9 1065727 1004453 25485 34649 32004 0 3 330533 23437 31250 = true := by
  decide +kernel

private theorem part_108 : entry 304 307 9 8 8 9 1065727 1004453 25485 32004 29339 0 3 312588 23437 31250 = true := by
  decide +kernel

private theorem part_109 : entry 304 307 9 8 8 9 1065727 1004453 25485 29339 26693 0 3 293288 23437 31250 = true := by
  decide +kernel

private theorem part_110 : entry 304 307 9 8 8 9 1065727 1004453 25485 26693 24060 0 3 272632 23437 31250 = true := by
  decide +kernel

private theorem part_111 : entry 304 307 9 8 8 9 1065727 1004453 25485 24060 21446 0 3 250189 23437 31250 = true := by
  decide +kernel

private theorem part_112 : entry 304 307 9 8 8 9 1065727 1004453 25485 21446 18741 0 3 225415 23437 31250 = true := by
  decide +kernel

private theorem part_113 : entry 304 307 9 8 8 9 1065727 1004453 25485 18741 15950 0 3 196003 23437 31250 = true := by
  decide +kernel

private theorem part_114 : entry 304 307 9 8 8 9 1065727 1004453 25485 15950 11995 2 3 158966 23437 31250 = true := by
  decide +kernel

private theorem part_115 : entry 304 307 9 8 8 9 1065727 1004453 25485 11995 4322 2 3 67457 23437 31250 = true := by
  decide +kernel

private theorem chain_116 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 4322 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 4322) < 23437)

private theorem chain_115 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 11995 23437 31250 :=
  ChainAt.cons part_115 (chain_116)

private theorem chain_105 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 39951 23437 31250 :=
  ChainAt.cons part_105 (ChainAt.cons part_106 (ChainAt.cons part_107 (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (ChainAt.cons part_111 (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (chain_115))))))))))

private theorem chain_72 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 46617 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (chain_76)))) (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (chain_105))))

private theorem chain_33 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 48126 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36))) (ChainAt.cons part_71 (chain_72))

private theorem part_117 : entry 304 307 9 8 8 9 1065727 1004453 25485 58991 54706 0 2 452245 31250 62500 = true := by
  decide +kernel

private theorem part_118 : entry 304 307 9 8 8 9 1065727 1004453 25485 54706 52198 0 2 431196 31250 62500 = true := by
  decide +kernel

private theorem part_120 : entry 304 307 9 8 8 9 1065727 1004453 25485 52198 48726 0 2 418340 31250 46875 = true := by
  decide +kernel

private theorem part_121 : entry 304 307 9 8 8 9 1065727 1004453 25485 48726 47067 0 2 399798 31250 46875 = true := by
  decide +kernel

private theorem part_123 : entry 304 307 9 8 8 9 1065727 1004453 25485 47067 44781 0 3 390597 31250 39062 = true := by
  decide +kernel

private theorem part_124 : entry 304 307 9 8 8 9 1065727 1004453 25485 44781 42240 0 3 377514 31250 39062 = true := by
  decide +kernel

private theorem part_125 : entry 304 307 9 8 8 9 1065727 1004453 25485 42240 39450 0 3 362360 31250 39062 = true := by
  decide +kernel

private theorem part_126 : entry 304 307 9 8 8 9 1065727 1004453 25485 39450 36517 0 3 344869 31250 39062 = true := by
  decide +kernel

private theorem part_127 : entry 304 307 9 8 8 9 1065727 1004453 25485 36517 33257 0 3 325350 31250 39062 = true := by
  decide +kernel

private theorem part_128 : entry 304 307 9 8 8 9 1065727 1004453 25485 33257 29973 0 3 301988 31250 39062 = true := by
  decide +kernel

private theorem part_129 : entry 304 307 9 8 8 9 1065727 1004453 25485 29973 26683 0 3 276180 31250 39062 = true := by
  decide +kernel

private theorem part_130 : entry 304 307 9 8 8 9 1065727 1004453 25485 26683 23122 0 3 247208 31250 39062 = true := by
  decide +kernel

private theorem part_131 : entry 304 307 9 8 8 9 1065727 1004453 25485 23122 19396 0 3 210552 31250 39062 = true := by
  decide +kernel

private theorem part_132 : entry 304 307 9 8 8 9 1065727 1004453 25485 19396 14858 0 3 161315 31250 39062 = true := by
  decide +kernel

private theorem chain_133 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 14858 31250 39062 :=
  ChainAt.close (by decide +kernel : min 39062 (Maple.exteriorCost 14858) < 31250)

private theorem chain_126 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 39450 31250 39062 :=
  ChainAt.cons part_126 (ChainAt.cons part_127 (ChainAt.cons part_128 (ChainAt.cons part_129 (ChainAt.cons part_130 (ChainAt.cons part_131 (ChainAt.cons part_132 (chain_133)))))))

private theorem part_134 : entry 304 307 9 8 8 9 1065727 1004453 25485 47067 44250 0 3 376567 39062 46875 = true := by
  decide +kernel

private theorem part_135 : entry 304 307 9 8 8 9 1065727 1004453 25485 44250 41103 0 3 359259 39062 46875 = true := by
  decide +kernel

private theorem part_136 : entry 304 307 9 8 8 9 1065727 1004453 25485 41103 37608 0 3 338731 39062 46875 = true := by
  decide +kernel

private theorem part_137 : entry 304 307 9 8 8 9 1065727 1004453 25485 37608 33699 0 3 314120 39062 46875 = true := by
  decide +kernel

private theorem part_138 : entry 304 307 9 8 8 9 1065727 1004453 25485 33699 29255 0 3 283639 39062 46875 = true := by
  decide +kernel

private theorem part_139 : entry 304 307 9 8 8 9 1065727 1004453 25485 29255 24332 0 3 243448 39062 46875 = true := by
  decide +kernel

private theorem part_140 : entry 304 307 9 8 8 9 1065727 1004453 25485 24332 18566 0 3 186375 39062 46875 = true := by
  decide +kernel

private theorem chain_141 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 18566 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 18566) < 39062)

private theorem chain_137 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 37608 39062 46875 :=
  ChainAt.cons part_137 (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (chain_141))))

private theorem chain_122 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 47067 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons part_123 (ChainAt.cons part_124 (ChainAt.cons part_125 (chain_126)))) (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (chain_137))))

private theorem part_142 : entry 304 307 9 8 8 9 1065727 1004453 25485 52198 48574 0 2 392612 46875 62500 = true := by
  decide +kernel

private theorem part_143 : entry 304 307 9 8 8 9 1065727 1004453 25485 48574 46308 0 3 370745 46875 62500 = true := by
  decide +kernel

private theorem part_144 : entry 304 307 9 8 8 9 1065727 1004453 25485 46308 43237 0 3 356280 46875 62500 = true := by
  decide +kernel

private theorem part_145 : entry 304 307 9 8 8 9 1065727 1004453 25485 43237 39804 0 3 335508 46875 62500 = true := by
  decide +kernel

private theorem part_146 : entry 304 307 9 8 8 9 1065727 1004453 25485 39804 35995 0 3 310331 46875 62500 = true := by
  decide +kernel

private theorem part_147 : entry 304 307 9 8 8 9 1065727 1004453 25485 35995 31621 0 3 279180 46875 62500 = true := by
  decide +kernel

private theorem part_148 : entry 304 307 9 8 8 9 1065727 1004453 25485 31621 27014 0 3 237109 46875 62500 = true := by
  decide +kernel

private theorem part_149 : entry 304 307 9 8 8 9 1065727 1004453 25485 27014 20962 0 3 178675 46875 62500 = true := by
  decide +kernel

private theorem chain_150 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 20962 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 20962) < 46875)

private theorem chain_148 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 31621 46875 62500 :=
  ChainAt.cons part_148 (ChainAt.cons part_149 (chain_150))

private theorem chain_119 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 52198 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_120 (ChainAt.cons part_121 (chain_122))) (ChainAt.cons part_142 (ChainAt.cons part_143 (ChainAt.cons part_144 (ChainAt.cons part_145 (ChainAt.cons part_146 (ChainAt.cons part_147 (chain_148)))))))

private theorem chain_29 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 58991 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))) (ChainAt.cons part_117 (ChainAt.cons part_118 (chain_119)))

private theorem chain_19 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 154763 0 62500 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29))))))))))

private theorem part_151 : entry 304 307 9 8 8 9 1065727 1004453 25485 154763 138783 0 2 771496 62500 125000 = true := by
  decide +kernel

private theorem part_152 : entry 304 307 9 8 8 9 1065727 1004453 25485 138783 122238 0 2 724650 62500 125000 = true := by
  decide +kernel

private theorem part_153 : entry 304 307 9 8 8 9 1065727 1004453 25485 122238 103938 0 2 672348 62500 125000 = true := by
  decide +kernel

private theorem part_154 : entry 304 307 9 8 8 9 1065727 1004453 25485 103938 86884 0 2 608659 62500 125000 = true := by
  decide +kernel

private theorem part_155 : entry 304 307 9 8 8 9 1065727 1004453 25485 86884 73417 0 2 541694 62500 125000 = true := by
  decide +kernel

private theorem part_156 : entry 304 307 9 8 8 9 1065727 1004453 25485 73417 64342 0 2 481255 62500 125000 = true := by
  decide +kernel

private theorem part_157 : entry 304 307 9 8 8 9 1065727 1004453 25485 64342 58935 0 2 434988 62500 125000 = true := by
  decide +kernel

private theorem part_158 : entry 304 307 9 8 8 9 1065727 1004453 25485 58935 55978 0 2 404429 62500 125000 = true := by
  decide +kernel

private theorem part_159 : entry 304 307 9 8 8 9 1065727 1004453 25485 55978 53978 0 2 386487 62500 125000 = true := by
  decide +kernel

private theorem part_160 : entry 304 307 9 8 8 9 1065727 1004453 25485 53978 52541 0 2 373760 62500 125000 = true := by
  decide +kernel

private theorem part_161 : entry 304 307 9 8 8 9 1065727 1004453 25485 52541 51233 0 2 364281 62500 125000 = true := by
  decide +kernel

private theorem part_163 : entry 304 307 9 8 8 9 1065727 1004453 25485 51233 47434 0 3 355383 62500 85417 = true := by
  decide +kernel

private theorem part_164 : entry 304 307 9 8 8 9 1065727 1004453 25485 47434 42761 0 3 327831 62500 85417 = true := by
  decide +kernel

private theorem part_165 : entry 304 307 9 8 8 9 1065727 1004453 25485 42761 37054 0 3 289330 62500 85417 = true := by
  decide +kernel

private theorem part_166 : entry 304 307 9 8 8 9 1065727 1004453 25485 37054 28922 0 3 230523 62500 85417 = true := by
  decide +kernel

private theorem chain_167 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 28922 62500 85417 :=
  ChainAt.close (by decide +kernel : min 85417 (Maple.exteriorCost 28922) < 62500)

private theorem part_168 : entry 304 307 9 8 8 9 1065727 1004453 25485 51233 44722 0 3 292207 85417 125000 = true := by
  decide +kernel

private theorem part_169 : entry 304 307 9 8 8 9 1065727 1004453 25485 44722 33293 0 3 212647 85417 125000 = true := by
  decide +kernel

private theorem chain_170 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 33293 85417 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 33293) < 85417)

private theorem chain_162 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 51233 62500 125000 :=
  ChainAt.split (mid:=85417) (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (chain_167))))) (ChainAt.cons part_168 (ChainAt.cons part_169 (chain_170)))

private theorem chain_161 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 52541 62500 125000 :=
  ChainAt.cons part_161 (chain_162)

private theorem chain_151 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 154763 62500 125000 :=
  ChainAt.cons part_151 (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (ChainAt.cons part_157 (ChainAt.cons part_158 (ChainAt.cons part_159 (ChainAt.cons part_160 (chain_161))))))))))

private theorem chain_18 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 154763 0 125000 :=
  ChainAt.split (mid:=62500) (chain_19) (chain_151)

private theorem part_171 : entry 304 307 9 8 8 9 1065727 1004453 25485 196069 179256 0 2 869888 125000 250000 = true := by
  decide +kernel

private theorem part_172 : entry 304 307 9 8 8 9 1065727 1004453 25485 179256 165845 0 2 823064 125000 250000 = true := by
  decide +kernel

private theorem part_173 : entry 304 307 9 8 8 9 1065727 1004453 25485 165845 155675 0 2 783319 125000 250000 = true := by
  decide +kernel

private theorem part_174 : entry 304 307 9 8 8 9 1065727 1004453 25485 155675 147096 0 2 751492 125000 250000 = true := by
  decide +kernel

private theorem part_175 : entry 304 307 9 8 8 9 1065727 1004453 25485 147096 132451 0 2 723321 125000 250000 = true := by
  decide +kernel

private theorem part_176 : entry 304 307 9 8 8 9 1065727 1004453 25485 132451 116360 0 2 671868 125000 250000 = true := by
  decide +kernel

private theorem part_177 : entry 304 307 9 8 8 9 1065727 1004453 25485 116360 100812 0 2 609027 125000 250000 = true := by
  decide +kernel

private theorem part_178 : entry 304 307 9 8 8 9 1065727 1004453 25485 100812 84341 0 2 539276 125000 250000 = true := by
  decide +kernel

private theorem part_179 : entry 304 307 9 8 8 9 1065727 1004453 25485 84341 69477 0 2 449253 125000 250000 = true := by
  decide +kernel

private theorem part_180 : entry 304 307 9 8 8 9 1065727 1004453 25485 69477 56240 0 2 336980 125000 250000 = true := by
  decide +kernel

private theorem chain_181 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 56240 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56240) < 125000)

private theorem chain_180 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 69477 125000 250000 :=
  ChainAt.cons part_180 (chain_181)

private theorem chain_9 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 196069 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18))))))))) (ChainAt.cons part_171 (ChainAt.cons part_172 (ChainAt.cons part_173 (ChainAt.cons part_174 (ChainAt.cons part_175 (ChainAt.cons part_176 (ChainAt.cons part_177 (ChainAt.cons part_178 (ChainAt.cons part_179 (chain_180))))))))))

private theorem part_182 : entry 304 307 9 8 8 9 1065727 1004453 25485 235869 196643 0 2 964654 250000 500000 = true := by
  decide +kernel

private theorem part_183 : entry 304 307 9 8 8 9 1065727 1004453 25485 196643 184270 0 2 844158 250000 500000 = true := by
  decide +kernel

private theorem part_184 : entry 304 307 9 8 8 9 1065727 1004453 25485 184270 173160 0 2 800674 250000 500000 = true := by
  decide +kernel

private theorem part_185 : entry 304 307 9 8 8 9 1065727 1004453 25485 173160 157261 0 2 758448 250000 500000 = true := by
  decide +kernel

private theorem part_186 : entry 304 307 9 8 8 9 1065727 1004453 25485 157261 137191 0 2 690992 250000 500000 = true := by
  decide +kernel

private theorem part_187 : entry 304 307 9 8 8 9 1065727 1004453 25485 137191 107804 0 2 586897 250000 500000 = true := by
  decide +kernel

private theorem chain_188 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 107804 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107804) < 250000)

private theorem chain_187 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 137191 250000 500000 :=
  ChainAt.cons part_187 (chain_188)

private theorem chain_3 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 235869 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))) (ChainAt.cons part_182 (ChainAt.cons part_183 (ChainAt.cons part_184 (ChainAt.cons part_185 (ChainAt.cons part_186 (chain_187))))))

private theorem part_189 : entry 304 307 9 8 8 9 1065727 1004453 25485 254000 208980 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_190 : entry 304 307 9 8 8 9 1065727 1004453 25485 208980 158047 0 2 796456 500000 1000000 = true := by
  decide +kernel

private theorem chain_191 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 158047 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 158047) < 500000)

private theorem chain_0 : ChainAt 304 307 9 8 8 9 1065727 1004453 25485 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_189 (ChainAt.cons part_190 (chain_191)))

private theorem covered : Covers 304 307 9 8 8 9 1065727 1004453 25485 :=
  chain_0

private theorem checked : verify 304 8 9 9 1065727 1004453 25485 4 = true := by
  decide +kernel

theorem closeK8H9B9N304M307 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 307) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
