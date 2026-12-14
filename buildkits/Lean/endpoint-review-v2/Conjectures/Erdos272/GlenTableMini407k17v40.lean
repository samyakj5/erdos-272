module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 17 and 17 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k17v40_0 : entry 407 449 44 15519 100563 17 17 40 254000 229620 1 7 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_1 : entry 407 449 44 15519 100563 17 17 40 229620 217578 1 7 960874 0 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_2 : entry 407 449 44 15519 100563 17 17 40 217578 211845 1 7 935406 0 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_3 : entry 407 449 44 15519 100563 17 17 40 211845 204592 1 7 923033 0 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_4 : entry 407 449 44 15519 100563 17 17 40 204592 201359 1 7 907137 0 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_6 : entry 407 449 44 15519 100563 17 17 40 201359 192321 1 7 899961 0 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_7 : entry 407 449 44 15519 100563 17 17 40 192321 189417 1 7 879589 0 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_9 : entry 407 449 44 15519 100563 17 17 40 189417 177246 2 8 872942 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_10 : entry 407 449 44 15519 100563 17 17 40 177246 165308 2 8 844512 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_11 : entry 407 449 44 15519 100563 17 17 40 165308 154710 2 8 815662 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_12 : entry 407 449 44 15519 100563 17 17 40 154710 145746 2 8 789164 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_13 : entry 407 449 44 15519 100563 17 17 40 145746 139952 2 8 766034 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_14 : entry 407 449 44 15519 100563 17 17 40 139952 134554 2 8 750704 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_15 : entry 407 449 44 15519 100563 17 17 40 134554 132056 2 8 736133 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_16 : entry 407 449 44 15519 100563 17 17 40 132056 130177 2 8 729291 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_17 : entry 407 449 44 15519 100563 17 17 40 130177 128146 2 8 724101 0 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_19 : entry 407 449 44 15519 100563 17 17 40 128146 112764 3 8 718450 0 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_20 : entry 407 449 44 15519 100563 17 17 40 112764 100733 3 8 674108 0 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_21 : entry 407 449 44 15519 100563 17 17 40 100733 93664 4 8 637270 0 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_22 : entry 407 449 44 15519 100563 17 17 40 93664 89289 4 8 614592 0 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_23 : entry 407 449 44 15519 100563 17 17 40 89289 86704 4 8 600126 0 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_25 : entry 407 449 44 15519 100563 17 17 40 86704 74833 4 8 591411 0 34931 = true := by
  decide +kernel

private theorem partMini407k17v40_26 : entry 407 449 44 15519 100563 17 17 40 74833 64676 4 337310 549613 0 34931 = true := by
  decide +kernel

private theorem partMini407k17v40_27 : entry 407 449 44 15519 100563 17 17 40 64676 51405 4 357919 511130 0 34931 = true := by
  decide +kernel

private theorem partMini407k17v40_28 : entry 407 449 44 15519 100563 17 17 40 51405 34397 4 385520 455954 0 34931 = true := by
  decide +kernel

private theorem partMini407k17v40_29 : entry 407 449 44 15519 100563 17 17 40 34397 10641 4 9 373429 0 34931 = true := by
  decide +kernel

private theorem partMini407k17v40_30 : entry 407 449 44 15519 100563 17 17 40 10641 0 4 9 208811 0 34931 = true := by
  decide +kernel

private theorem chainMini407k17v40_27 : ChainAt 407 449 44 15519 100563 17 17 40 64676 0 34931 :=
  ChainAt.cons partMini407k17v40_27 (ChainAt.cons partMini407k17v40_28 (ChainAt.cons partMini407k17v40_29 (ChainAt.endAt partMini407k17v40_30)))

private theorem partMini407k17v40_31 : entry 407 449 44 15519 100563 17 17 40 86704 82983 4 8 564854 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_32 : entry 407 449 44 15519 100563 17 17 40 82983 78955 4 255840 550550 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_33 : entry 407 449 44 15519 100563 17 17 40 78955 73624 4 263684 534602 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_34 : entry 407 449 44 15519 100563 17 17 40 73624 66617 4 274159 512673 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_35 : entry 407 449 44 15519 100563 17 17 40 66617 57687 4 288095 482208 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_36 : entry 407 449 44 15519 100563 17 17 40 57687 46093 5 274985 440056 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_37 : entry 407 449 44 15519 100563 17 17 40 46093 30459 4 9 377623 34931 69863 = true := by
  decide +kernel

private theorem partMini407k17v40_38 : entry 407 449 44 15519 100563 17 17 40 30459 4633 4 9 268070 34931 69863 = true := by
  decide +kernel

private theorem chainMini407k17v40_39 : ChainAt 407 449 44 15519 100563 17 17 40 4633 34931 69863 :=
  ChainAt.close (by decide +kernel : min 69863 (Maple.exteriorCost 4633) < 34931)

private theorem chainMini407k17v40_33 : ChainAt 407 449 44 15519 100563 17 17 40 78955 34931 69863 :=
  ChainAt.cons partMini407k17v40_33 (ChainAt.cons partMini407k17v40_34 (ChainAt.cons partMini407k17v40_35 (ChainAt.cons partMini407k17v40_36 (ChainAt.cons partMini407k17v40_37 (ChainAt.cons partMini407k17v40_38 (chainMini407k17v40_39))))))

private theorem chainMini407k17v40_24 : ChainAt 407 449 44 15519 100563 17 17 40 86704 0 69863 :=
  ChainAt.split (mid:=34931) (ChainAt.cons partMini407k17v40_25 (ChainAt.cons partMini407k17v40_26 (chainMini407k17v40_27))) (ChainAt.cons partMini407k17v40_31 (ChainAt.cons partMini407k17v40_32 (chainMini407k17v40_33)))

private theorem partMini407k17v40_40 : entry 407 449 44 15519 100563 17 17 40 128146 115926 3 8 686968 69863 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_41 : entry 407 449 44 15519 100563 17 17 40 115926 108164 3 8 645826 69863 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_42 : entry 407 449 44 15519 100563 17 17 40 108164 103971 3 8 618084 69863 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_43 : entry 407 449 44 15519 100563 17 17 40 103971 101266 4 8 602494 69863 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_44 : entry 407 449 44 15519 100563 17 17 40 101266 99449 4 8 592189 69863 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_46 : entry 407 449 44 15519 100563 17 17 40 99449 93056 4 8 585151 69863 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_47 : entry 407 449 44 15519 100563 17 17 40 93056 89273 4 8 559579 69863 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_48 : entry 407 449 44 15519 100563 17 17 40 89273 87074 4 8 543794 69863 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_50 : entry 407 449 44 15519 100563 17 17 40 87074 82666 4 183803 534371 69863 87328 = true := by
  decide +kernel

private theorem partMini407k17v40_51 : entry 407 449 44 15519 100563 17 17 40 82666 76771 4 192182 514878 69863 87328 = true := by
  decide +kernel

private theorem partMini407k17v40_52 : entry 407 449 44 15519 100563 17 17 40 76771 68924 5 173974 487380 69863 87328 = true := by
  decide +kernel

private theorem partMini407k17v40_53 : entry 407 449 44 15519 100563 17 17 40 68924 58321 5 188796 447664 69863 87328 = true := by
  decide +kernel

private theorem partMini407k17v40_54 : entry 407 449 44 15519 100563 17 17 40 58321 44156 5 209163 386113 69863 87328 = true := by
  decide +kernel

private theorem partMini407k17v40_55 : entry 407 449 44 15519 100563 17 17 40 44156 25005 5 9 276762 69863 87328 = true := by
  decide +kernel

private theorem chainMini407k17v40_56 : ChainAt 407 449 44 15519 100563 17 17 40 25005 69863 87328 :=
  ChainAt.close (by decide +kernel : min 87328 (Maple.exteriorCost 25005) < 69863)

private theorem partMini407k17v40_57 : entry 407 449 44 15519 100563 17 17 40 87074 82986 4 8 515582 87328 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_58 : entry 407 449 44 15519 100563 17 17 40 82986 78274 5 130830 495925 87328 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_59 : entry 407 449 44 15519 100563 17 17 40 78274 71928 5 139542 472015 87328 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_60 : entry 407 449 44 15519 100563 17 17 40 71928 63579 5 151387 437222 87328 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_61 : entry 407 449 44 15519 100563 17 17 40 63579 52408 5 167176 385271 87328 104794 = true := by
  decide +kernel

private theorem partMini407k17v40_62 : entry 407 449 44 15519 100563 17 17 40 52408 37368 5 188679 296231 87328 104794 = true := by
  decide +kernel

private theorem chainMini407k17v40_63 : ChainAt 407 449 44 15519 100563 17 17 40 37368 87328 104794 :=
  ChainAt.close (by decide +kernel : min 104794 (Maple.exteriorCost 37368) < 87328)

private theorem chainMini407k17v40_49 : ChainAt 407 449 44 15519 100563 17 17 40 87074 69863 104794 :=
  ChainAt.split (mid:=87328) (ChainAt.cons partMini407k17v40_50 (ChainAt.cons partMini407k17v40_51 (ChainAt.cons partMini407k17v40_52 (ChainAt.cons partMini407k17v40_53 (ChainAt.cons partMini407k17v40_54 (ChainAt.cons partMini407k17v40_55 (chainMini407k17v40_56))))))) (ChainAt.cons partMini407k17v40_57 (ChainAt.cons partMini407k17v40_58 (ChainAt.cons partMini407k17v40_59 (ChainAt.cons partMini407k17v40_60 (ChainAt.cons partMini407k17v40_61 (ChainAt.cons partMini407k17v40_62 (chainMini407k17v40_63)))))))

private theorem chainMini407k17v40_48 : ChainAt 407 449 44 15519 100563 17 17 40 89273 69863 104794 :=
  ChainAt.cons partMini407k17v40_48 (chainMini407k17v40_49)

private theorem partMini407k17v40_64 : entry 407 449 44 15519 100563 17 17 40 99449 93469 4 8 553601 104794 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_65 : entry 407 449 44 15519 100563 17 17 40 93469 89655 4 8 525947 104794 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_66 : entry 407 449 44 15519 100563 17 17 40 89655 87588 4 8 507312 104794 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_68 : entry 407 449 44 15519 100563 17 17 40 87588 83910 4 8 496840 104794 122260 = true := by
  decide +kernel

private theorem partMini407k17v40_69 : entry 407 449 44 15519 100563 17 17 40 83910 79644 5 97807 477475 104794 122260 = true := by
  decide +kernel

private theorem partMini407k17v40_70 : entry 407 449 44 15519 100563 17 17 40 79644 74107 5 105621 453661 104794 122260 = true := by
  decide +kernel

private theorem partMini407k17v40_71 : entry 407 449 44 15519 100563 17 17 40 74107 66727 5 115847 420059 104794 122260 = true := by
  decide +kernel

private theorem partMini407k17v40_72 : entry 407 449 44 15519 100563 17 17 40 66727 56695 5 129630 368641 104794 122260 = true := by
  decide +kernel

private theorem partMini407k17v40_73 : entry 407 449 44 15519 100563 17 17 40 56695 42246 5 148658 275145 104794 122260 = true := by
  decide +kernel

private theorem chainMini407k17v40_74 : ChainAt 407 449 44 15519 100563 17 17 40 42246 104794 122260 :=
  ChainAt.close (by decide +kernel : min 122260 (Maple.exteriorCost 42246) < 104794)

private theorem partMini407k17v40_75 : entry 407 449 44 15519 100563 17 17 40 87588 85053 4 8 472294 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_76 : entry 407 449 44 15519 100563 17 17 40 85053 82195 5 64628 457386 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_77 : entry 407 449 44 15519 100563 17 17 40 82195 78488 5 69810 439733 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_78 : entry 407 449 44 15519 100563 17 17 40 78488 73620 5 76567 415242 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_79 : entry 407 449 44 15519 100563 17 17 40 73620 67004 5 85505 379530 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_80 : entry 407 449 44 15519 100563 17 17 40 67004 57499 5 97772 320831 122260 139726 = true := by
  decide +kernel

private theorem partMini407k17v40_81 : entry 407 449 44 15519 100563 17 17 40 57499 35889 5 115645 145340 122260 139726 = true := by
  decide +kernel

private theorem chainMini407k17v40_82 : ChainAt 407 449 44 15519 100563 17 17 40 35889 122260 139726 :=
  ChainAt.close (by decide +kernel : min 139726 (Maple.exteriorCost 35889) < 122260)

private theorem chainMini407k17v40_67 : ChainAt 407 449 44 15519 100563 17 17 40 87588 104794 139726 :=
  ChainAt.split (mid:=122260) (ChainAt.cons partMini407k17v40_68 (ChainAt.cons partMini407k17v40_69 (ChainAt.cons partMini407k17v40_70 (ChainAt.cons partMini407k17v40_71 (ChainAt.cons partMini407k17v40_72 (ChainAt.cons partMini407k17v40_73 (chainMini407k17v40_74))))))) (ChainAt.cons partMini407k17v40_75 (ChainAt.cons partMini407k17v40_76 (ChainAt.cons partMini407k17v40_77 (ChainAt.cons partMini407k17v40_78 (ChainAt.cons partMini407k17v40_79 (ChainAt.cons partMini407k17v40_80 (ChainAt.cons partMini407k17v40_81 (chainMini407k17v40_82))))))))

private theorem chainMini407k17v40_66 : ChainAt 407 449 44 15519 100563 17 17 40 89655 104794 139726 :=
  ChainAt.cons partMini407k17v40_66 (chainMini407k17v40_67)

private theorem chainMini407k17v40_45 : ChainAt 407 449 44 15519 100563 17 17 40 99449 69863 139726 :=
  ChainAt.split (mid:=104794) (ChainAt.cons partMini407k17v40_46 (ChainAt.cons partMini407k17v40_47 (chainMini407k17v40_48))) (ChainAt.cons partMini407k17v40_64 (ChainAt.cons partMini407k17v40_65 (chainMini407k17v40_66)))

private theorem chainMini407k17v40_18 : ChainAt 407 449 44 15519 100563 17 17 40 128146 0 139726 :=
  ChainAt.split (mid:=69863) (ChainAt.cons partMini407k17v40_19 (ChainAt.cons partMini407k17v40_20 (ChainAt.cons partMini407k17v40_21 (ChainAt.cons partMini407k17v40_22 (ChainAt.cons partMini407k17v40_23 (chainMini407k17v40_24)))))) (ChainAt.cons partMini407k17v40_40 (ChainAt.cons partMini407k17v40_41 (ChainAt.cons partMini407k17v40_42 (ChainAt.cons partMini407k17v40_43 (ChainAt.cons partMini407k17v40_44 (chainMini407k17v40_45))))))

private theorem chainMini407k17v40_13 : ChainAt 407 449 44 15519 100563 17 17 40 145746 0 139726 :=
  ChainAt.cons partMini407k17v40_13 (ChainAt.cons partMini407k17v40_14 (ChainAt.cons partMini407k17v40_15 (ChainAt.cons partMini407k17v40_16 (ChainAt.cons partMini407k17v40_17 (chainMini407k17v40_18)))))

private theorem partMini407k17v40_83 : entry 407 449 44 15519 100563 17 17 40 189417 179542 1 8 847733 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_84 : entry 407 449 44 15519 100563 17 17 40 179542 169908 2 8 819160 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_85 : entry 407 449 44 15519 100563 17 17 40 169908 162338 2 7 790072 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_86 : entry 407 449 44 15519 100563 17 17 40 162338 156946 2 8 766264 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_87 : entry 407 449 44 15519 100563 17 17 40 156946 151104 2 8 748737 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_88 : entry 407 449 44 15519 100563 17 17 40 151104 144855 2 8 729157 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_89 : entry 407 449 44 15519 100563 17 17 40 144855 139570 2 8 707462 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_90 : entry 407 449 44 15519 100563 17 17 40 139570 136559 3 8 688442 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_91 : entry 407 449 44 15519 100563 17 17 40 136559 134755 3 8 677303 139726 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_93 : entry 407 449 44 15519 100563 17 17 40 134755 123559 3 8 670517 139726 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_94 : entry 407 449 44 15519 100563 17 17 40 123559 116894 3 8 626280 139726 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_95 : entry 407 449 44 15519 100563 17 17 40 116894 112341 3 8 597910 139726 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_96 : entry 407 449 44 15519 100563 17 17 40 112341 109847 3 8 577468 139726 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_98 : entry 407 449 44 15519 100563 17 17 40 109847 103906 4 8 565853 139726 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_99 : entry 407 449 44 15519 100563 17 17 40 103906 100211 4 8 536809 139726 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_100 : entry 407 449 44 15519 100563 17 17 40 100211 97536 4 8 517613 139726 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_102 : entry 407 449 44 15519 100563 17 17 40 97536 91693 4 8 503080 139726 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_103 : entry 407 449 44 15519 100563 17 17 40 91693 88381 4 8 469096 139726 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_104 : entry 407 449 44 15519 100563 17 17 40 88381 86408 4 8 448160 139726 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_106 : entry 407 449 44 15519 100563 17 17 40 86408 82970 5 31308 434978 139726 148458 = true := by
  decide +kernel

private theorem partMini407k17v40_107 : entry 407 449 44 15519 100563 17 17 40 82970 78246 5 37488 410464 139726 148458 = true := by
  decide +kernel

private theorem partMini407k17v40_108 : entry 407 449 44 15519 100563 17 17 40 78246 71621 5 46036 372564 139726 148458 = true := by
  decide +kernel

private theorem partMini407k17v40_109 : entry 407 449 44 15519 100563 17 17 40 71621 61633 5 58137 305185 139726 148458 = true := by
  decide +kernel

private theorem chainMini407k17v40_110 : ChainAt 407 449 44 15519 100563 17 17 40 61633 139726 148458 :=
  ChainAt.close (by decide +kernel : min 148458 (Maple.exteriorCost 61633) < 139726)

private theorem partMini407k17v40_111 : entry 407 449 44 15519 100563 17 17 40 86408 83216 5 15950 416958 148458 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_112 : entry 407 449 44 15519 100563 17 17 40 83216 78772 5 21668 391765 148458 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_113 : entry 407 449 44 15519 100563 17 17 40 78772 72272 5 29677 351487 148458 157191 = true := by
  decide +kernel

private theorem partMini407k17v40_114 : entry 407 449 44 15519 100563 17 17 40 72272 61943 5 41497 270172 148458 157191 = true := by
  decide +kernel

private theorem chainMini407k17v40_115 : ChainAt 407 449 44 15519 100563 17 17 40 61943 148458 157191 :=
  ChainAt.close (by decide +kernel : min 157191 (Maple.exteriorCost 61943) < 148458)

private theorem chainMini407k17v40_105 : ChainAt 407 449 44 15519 100563 17 17 40 86408 139726 157191 :=
  ChainAt.split (mid:=148458) (ChainAt.cons partMini407k17v40_106 (ChainAt.cons partMini407k17v40_107 (ChainAt.cons partMini407k17v40_108 (ChainAt.cons partMini407k17v40_109 (chainMini407k17v40_110))))) (ChainAt.cons partMini407k17v40_111 (ChainAt.cons partMini407k17v40_112 (ChainAt.cons partMini407k17v40_113 (ChainAt.cons partMini407k17v40_114 (chainMini407k17v40_115)))))

private theorem partMini407k17v40_116 : entry 407 449 44 15519 100563 17 17 40 97536 93797 4 8 476663 157191 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_117 : entry 407 449 44 15519 100563 17 17 40 93797 91469 4 8 452121 157191 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_119 : entry 407 449 44 15519 100563 17 17 40 91469 88275 4 8 435740 157191 165924 = true := by
  decide +kernel

private theorem partMini407k17v40_120 : entry 407 449 44 15519 100563 17 17 40 88275 85784 5 9 411539 157191 165924 = true := by
  decide +kernel

private theorem partMini407k17v40_121 : entry 407 449 44 15519 100563 17 17 40 85784 82217 5 1753 390912 157191 165924 = true := by
  decide +kernel

private theorem partMini407k17v40_122 : entry 407 449 44 15519 100563 17 17 40 82217 76884 5 8129 357669 157191 165924 = true := by
  decide +kernel

private theorem partMini407k17v40_123 : entry 407 449 44 15519 100563 17 17 40 76884 68502 5 17731 293344 157191 165924 = true := by
  decide +kernel

private theorem chainMini407k17v40_124 : ChainAt 407 449 44 15519 100563 17 17 40 68502 157191 165924 :=
  ChainAt.close (by decide +kernel : min 165924 (Maple.exteriorCost 68502) < 157191)

private theorem partMini407k17v40_125 : entry 407 449 44 15519 100563 17 17 40 91469 88252 4 8 416535 165924 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_126 : entry 407 449 44 15519 100563 17 17 40 88252 85422 5 9 389084 165924 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_127 : entry 407 449 44 15519 100563 17 17 40 85422 81150 5 9 361740 165924 174657 = true := by
  decide +kernel

private theorem partMini407k17v40_128 : entry 407 449 44 15519 100563 17 17 40 81150 74372 5 9 310842 165924 174657 = true := by
  decide +kernel

private theorem chainMini407k17v40_129 : ChainAt 407 449 44 15519 100563 17 17 40 74372 165924 174657 :=
  ChainAt.close (by decide +kernel : min 174657 (Maple.exteriorCost 74372) < 165924)

private theorem chainMini407k17v40_118 : ChainAt 407 449 44 15519 100563 17 17 40 91469 157191 174657 :=
  ChainAt.split (mid:=165924) (ChainAt.cons partMini407k17v40_119 (ChainAt.cons partMini407k17v40_120 (ChainAt.cons partMini407k17v40_121 (ChainAt.cons partMini407k17v40_122 (ChainAt.cons partMini407k17v40_123 (chainMini407k17v40_124)))))) (ChainAt.cons partMini407k17v40_125 (ChainAt.cons partMini407k17v40_126 (ChainAt.cons partMini407k17v40_127 (ChainAt.cons partMini407k17v40_128 (chainMini407k17v40_129)))))

private theorem chainMini407k17v40_101 : ChainAt 407 449 44 15519 100563 17 17 40 97536 139726 174657 :=
  ChainAt.split (mid:=157191) (ChainAt.cons partMini407k17v40_102 (ChainAt.cons partMini407k17v40_103 (ChainAt.cons partMini407k17v40_104 (chainMini407k17v40_105)))) (ChainAt.cons partMini407k17v40_116 (ChainAt.cons partMini407k17v40_117 (chainMini407k17v40_118)))

private theorem partMini407k17v40_130 : entry 407 449 44 15519 100563 17 17 40 109847 103723 4 8 524402 174657 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_131 : entry 407 449 44 15519 100563 17 17 40 103723 99752 4 8 487130 174657 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_132 : entry 407 449 44 15519 100563 17 17 40 99752 97080 4 8 460352 174657 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_133 : entry 407 449 44 15519 100563 17 17 40 97080 95235 4 8 440807 174657 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_135 : entry 407 449 44 15519 100563 17 17 40 95235 91670 4 8 426419 174657 192123 = true := by
  decide +kernel

private theorem partMini407k17v40_136 : entry 407 449 44 15519 100563 17 17 40 91670 89186 4 8 395952 174657 192123 = true := by
  decide +kernel

private theorem partMini407k17v40_137 : entry 407 449 44 15519 100563 17 17 40 89186 87334 4 8 371927 174657 192123 = true := by
  decide +kernel

private theorem partMini407k17v40_139 : entry 407 449 44 15519 100563 17 17 40 87334 83359 5 9 351877 174657 183390 = true := by
  decide +kernel

private theorem partMini407k17v40_140 : entry 407 449 44 15519 100563 17 17 40 83359 76718 5 9 298100 174657 183390 = true := by
  decide +kernel

private theorem chainMini407k17v40_141 : ChainAt 407 449 44 15519 100563 17 17 40 76718 174657 183390 :=
  ChainAt.close (by decide +kernel : min 183390 (Maple.exteriorCost 76718) < 174657)

private theorem partMini407k17v40_142 : entry 407 449 44 15519 100563 17 17 40 87334 82064 5 9 313122 183390 192123 = true := by
  decide +kernel

private theorem chainMini407k17v40_143 : ChainAt 407 449 44 15519 100563 17 17 40 82064 183390 192123 :=
  ChainAt.close (by decide +kernel : min 192123 (Maple.exteriorCost 82064) < 183390)

private theorem chainMini407k17v40_138 : ChainAt 407 449 44 15519 100563 17 17 40 87334 174657 192123 :=
  ChainAt.split (mid:=183390) (ChainAt.cons partMini407k17v40_139 (ChainAt.cons partMini407k17v40_140 (chainMini407k17v40_141))) (ChainAt.cons partMini407k17v40_142 (chainMini407k17v40_143))

private theorem partMini407k17v40_144 : entry 407 449 44 15519 100563 17 17 40 95235 90737 4 8 377941 192123 209589 = true := by
  decide +kernel

private theorem partMini407k17v40_145 : entry 407 449 44 15519 100563 17 17 40 90737 85796 4 8 319576 192123 209589 = true := by
  decide +kernel

private theorem chainMini407k17v40_146 : ChainAt 407 449 44 15519 100563 17 17 40 85796 192123 209589 :=
  ChainAt.close (by decide +kernel : min 209589 (Maple.exteriorCost 85796) < 192123)

private theorem chainMini407k17v40_134 : ChainAt 407 449 44 15519 100563 17 17 40 95235 174657 209589 :=
  ChainAt.split (mid:=192123) (ChainAt.cons partMini407k17v40_135 (ChainAt.cons partMini407k17v40_136 (ChainAt.cons partMini407k17v40_137 (chainMini407k17v40_138)))) (ChainAt.cons partMini407k17v40_144 (ChainAt.cons partMini407k17v40_145 (chainMini407k17v40_146)))

private theorem chainMini407k17v40_133 : ChainAt 407 449 44 15519 100563 17 17 40 97080 174657 209589 :=
  ChainAt.cons partMini407k17v40_133 (chainMini407k17v40_134)

private theorem chainMini407k17v40_97 : ChainAt 407 449 44 15519 100563 17 17 40 109847 139726 209589 :=
  ChainAt.split (mid:=174657) (ChainAt.cons partMini407k17v40_98 (ChainAt.cons partMini407k17v40_99 (ChainAt.cons partMini407k17v40_100 (chainMini407k17v40_101)))) (ChainAt.cons partMini407k17v40_130 (ChainAt.cons partMini407k17v40_131 (ChainAt.cons partMini407k17v40_132 (chainMini407k17v40_133))))

private theorem partMini407k17v40_147 : entry 407 449 44 15519 100563 17 17 40 134755 125167 3 8 616774 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_148 : entry 407 449 44 15519 100563 17 17 40 125167 119005 3 8 566233 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_149 : entry 407 449 44 15519 100563 17 17 40 119005 115033 3 8 529532 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_150 : entry 407 449 44 15519 100563 17 17 40 115033 110551 3 8 503434 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_151 : entry 407 449 44 15519 100563 17 17 40 110551 106271 4 8 470843 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_152 : entry 407 449 44 15519 100563 17 17 40 106271 101777 4 8 435324 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_153 : entry 407 449 44 15519 100563 17 17 40 101777 96371 4 8 390576 209589 279453 = true := by
  decide +kernel

private theorem partMini407k17v40_154 : entry 407 449 44 15519 100563 17 17 40 96371 89370 4 8 313251 209589 279453 = true := by
  decide +kernel

private theorem chainMini407k17v40_155 : ChainAt 407 449 44 15519 100563 17 17 40 89370 209589 279453 :=
  ChainAt.close (by decide +kernel : min 279453 (Maple.exteriorCost 89370) < 209589)

private theorem chainMini407k17v40_92 : ChainAt 407 449 44 15519 100563 17 17 40 134755 139726 279453 :=
  ChainAt.split (mid:=209589) (ChainAt.cons partMini407k17v40_93 (ChainAt.cons partMini407k17v40_94 (ChainAt.cons partMini407k17v40_95 (ChainAt.cons partMini407k17v40_96 (chainMini407k17v40_97))))) (ChainAt.cons partMini407k17v40_147 (ChainAt.cons partMini407k17v40_148 (ChainAt.cons partMini407k17v40_149 (ChainAt.cons partMini407k17v40_150 (ChainAt.cons partMini407k17v40_151 (ChainAt.cons partMini407k17v40_152 (ChainAt.cons partMini407k17v40_153 (ChainAt.cons partMini407k17v40_154 (chainMini407k17v40_155)))))))))

private theorem chainMini407k17v40_87 : ChainAt 407 449 44 15519 100563 17 17 40 156946 139726 279453 :=
  ChainAt.cons partMini407k17v40_87 (ChainAt.cons partMini407k17v40_88 (ChainAt.cons partMini407k17v40_89 (ChainAt.cons partMini407k17v40_90 (ChainAt.cons partMini407k17v40_91 (chainMini407k17v40_92)))))

private theorem chainMini407k17v40_8 : ChainAt 407 449 44 15519 100563 17 17 40 189417 0 279453 :=
  ChainAt.split (mid:=139726) (ChainAt.cons partMini407k17v40_9 (ChainAt.cons partMini407k17v40_10 (ChainAt.cons partMini407k17v40_11 (ChainAt.cons partMini407k17v40_12 (chainMini407k17v40_13))))) (ChainAt.cons partMini407k17v40_83 (ChainAt.cons partMini407k17v40_84 (ChainAt.cons partMini407k17v40_85 (ChainAt.cons partMini407k17v40_86 (chainMini407k17v40_87)))))

private theorem partMini407k17v40_156 : entry 407 449 44 15519 100563 17 17 40 201359 185736 1 8 851711 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_157 : entry 407 449 44 15519 100563 17 17 40 185736 179488 1 8 793942 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_158 : entry 407 449 44 15519 100563 17 17 40 179488 168138 2 7 768924 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_159 : entry 407 449 44 15519 100563 17 17 40 168138 152645 2 8 719835 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_160 : entry 407 449 44 15519 100563 17 17 40 152645 138808 2 8 642187 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_161 : entry 407 449 44 15519 100563 17 17 40 138808 124103 3 8 554754 279453 1000000 = true := by
  decide +kernel

private theorem partMini407k17v40_162 : entry 407 449 44 15519 100563 17 17 40 124103 108944 3 8 406853 279453 1000000 = true := by
  decide +kernel

private theorem chainMini407k17v40_163 : ChainAt 407 449 44 15519 100563 17 17 40 108944 279453 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 108944) < 279453)

private theorem chainMini407k17v40_5 : ChainAt 407 449 44 15519 100563 17 17 40 201359 0 1000000 :=
  ChainAt.split (mid:=279453) (ChainAt.cons partMini407k17v40_6 (ChainAt.cons partMini407k17v40_7 (chainMini407k17v40_8))) (ChainAt.cons partMini407k17v40_156 (ChainAt.cons partMini407k17v40_157 (ChainAt.cons partMini407k17v40_158 (ChainAt.cons partMini407k17v40_159 (ChainAt.cons partMini407k17v40_160 (ChainAt.cons partMini407k17v40_161 (ChainAt.cons partMini407k17v40_162 (chainMini407k17v40_163))))))))

theorem coverMini407k17v40 : Covers 407 449 44 15519 100563 17 17 40 :=
  ChainAt.cons partMini407k17v40_0 (ChainAt.cons partMini407k17v40_1 (ChainAt.cons partMini407k17v40_2 (ChainAt.cons partMini407k17v40_3 (ChainAt.cons partMini407k17v40_4 (chainMini407k17v40_5)))))


private theorem gainMini407k17v40 : WorstPoint.Gram.checkGain false 17 31356 407 43 = true := by
  decide +kernel

private theorem tollMini407k17v40 : PairRay.CrestPrime.toll 407 449 17 449 ≤ 15519*407 := by
  decide +kernel

theorem rangeMini407k17v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 17 ≤ Y.card) (hY : Y.card ≤ 17) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=17) (H:=17) (p:=15519) (L:=100563) (m:=44) (v:=40) (P:=31356)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k17v40 (by decide) gainMini407k17v40
    (by decide) (by decide) coverMini407k17v40

end Conjectures.Erdos272.ShortBound.Glen
