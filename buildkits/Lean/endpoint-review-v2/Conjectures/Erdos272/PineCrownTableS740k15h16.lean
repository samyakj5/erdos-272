module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 15 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k15h16 : Mid.Policy := ⟨740, 799, 8, 5, 8567, 96232, false⟩

private theorem gainS740k15h16 : WorstPoint.Gram.checkGain true 15 37902 740 60 = true := by
  decide +kernel

private theorem tollS740k15h16 : WorstPoint.hitToll policyS740k15h16 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k15h16_0 : entry true policyS740k15h16 15 16 254000 140738 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_1 : entry true policyS740k15h16 15 16 140738 118779 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_2 : entry true policyS740k15h16 15 16 118779 102881 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_3 : entry true policyS740k15h16 15 16 102881 92306 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_4 : entry true policyS740k15h16 15 16 92306 85175 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_5 : entry true policyS740k15h16 15 16 85175 80401 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_6 : entry true policyS740k15h16 15 16 80401 73964 4 1221385 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_7 : entry true policyS740k15h16 15 16 73964 68630 4 1115491 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_8 : entry true policyS740k15h16 15 16 68630 63904 4 1057237 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_9 : entry true policyS740k15h16 15 16 63904 60111 4 1014469 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_10 : entry true policyS740k15h16 15 16 60111 56946 4 983503 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_11 : entry true policyS740k15h16 15 16 56946 54361 4 957337 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_12 : entry true policyS740k15h16 15 16 54361 52273 4 935419 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_13 : entry true policyS740k15h16 15 16 52273 50523 4 917333 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_14 : entry true policyS740k15h16 15 16 50523 49109 4 901895 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_15 : entry true policyS740k15h16 15 16 49109 47966 4 889225 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_16 : entry true policyS740k15h16 15 16 47966 46998 4 878847 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_17 : entry true policyS740k15h16 15 16 46998 46247 4 869963 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_18 : entry true policyS740k15h16 15 16 46247 45671 4 863007 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_19 : entry true policyS740k15h16 15 16 45671 45076 4 857633 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_20 : entry true policyS740k15h16 15 16 45076 44614 4 852047 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_21 : entry true policyS740k15h16 15 16 44614 44256 4 847683 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_22 : entry true policyS740k15h16 15 16 44256 43964 4 844287 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_23 : entry true policyS740k15h16 15 16 43964 43682 4 841505 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_24 : entry true policyS740k15h16 15 16 43682 43458 4 838811 0 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_26 : entry true policyS740k15h16 15 16 43458 40463 4 836665 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_27 : entry true policyS740k15h16 15 16 40463 38367 4 807419 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_28 : entry true policyS740k15h16 15 16 38367 36923 4 786301 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_29 : entry true policyS740k15h16 15 16 36923 35749 4 771417 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_30 : entry true policyS740k15h16 15 16 35749 34934 4 759099 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_31 : entry true policyS740k15h16 15 16 34934 34380 4 750427 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_32 : entry true policyS740k15h16 15 16 34380 34001 4 744475 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_33 : entry true policyS740k15h16 15 16 34001 33759 4 740377 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_34 : entry true policyS740k15h16 15 16 33759 33441 4 737747 0 45531 = true := by
  decide +kernel

private theorem partS740k15h16_36 : entry true policyS740k15h16 15 16 33441 31773 4 734277 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_37 : entry true policyS740k15h16 15 16 31773 30515 4 715801 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_38 : entry true policyS740k15h16 15 16 30515 29597 4 701543 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_39 : entry true policyS740k15h16 15 16 29597 28859 4 690953 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_40 : entry true policyS740k15h16 15 16 28859 28333 4 682319 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_41 : entry true policyS740k15h16 15 16 28333 27964 4 676099 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_42 : entry true policyS740k15h16 15 16 27964 27699 4 671699 0 22765 = true := by
  decide +kernel

private theorem partS740k15h16_44 : entry true policyS740k15h16 15 16 27699 26805 4 668523 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_45 : entry true policyS740k15h16 15 16 26805 26101 4 657691 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_46 : entry true policyS740k15h16 15 16 26101 25614 4 649035 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_47 : entry true policyS740k15h16 15 16 25614 25180 5 642977 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_48 : entry true policyS740k15h16 15 16 25180 24645 5 637531 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_49 : entry true policyS740k15h16 15 16 24645 24090 5 630751 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_50 : entry true policyS740k15h16 15 16 24090 23476 5 623641 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_51 : entry true policyS740k15h16 15 16 23476 22794 5 615677 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_52 : entry true policyS740k15h16 15 16 22794 22022 5 606709 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_53 : entry true policyS740k15h16 15 16 22022 21165 5 596395 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_54 : entry true policyS740k15h16 15 16 21165 20174 5 584729 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_55 : entry true policyS740k15h16 15 16 20174 17648 4 570942 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_56 : entry true policyS740k15h16 15 16 17648 10342 4 534184 0 11382 = true := by
  decide +kernel

private theorem partS740k15h16_57 : entry true policyS740k15h16 15 16 10342 0 3 409584 0 11382 = true := by
  decide +kernel

private theorem chainS740k15h16_55 : ChainAt true policyS740k15h16 15 16 20174 0 11382 :=
  ChainAt.cons partS740k15h16_55 (ChainAt.cons partS740k15h16_56 (ChainAt.endAt partS740k15h16_57))

private theorem partS740k15h16_58 : entry true policyS740k15h16 15 16 27699 27159 4 668523 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_59 : entry true policyS740k15h16 15 16 27159 26728 4 662001 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_60 : entry true policyS740k15h16 15 16 26728 26413 4 656751 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_61 : entry true policyS740k15h16 15 16 26413 26157 5 652885 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_62 : entry true policyS740k15h16 15 16 26157 25907 5 649727 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_63 : entry true policyS740k15h16 15 16 25907 25619 5 646629 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_64 : entry true policyS740k15h16 15 16 25619 25273 5 643039 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_65 : entry true policyS740k15h16 15 16 25273 24840 5 638701 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_66 : entry true policyS740k15h16 15 16 24840 24379 5 633231 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_67 : entry true policyS740k15h16 15 16 24379 23885 5 627353 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_68 : entry true policyS740k15h16 15 16 23885 23304 5 620993 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_69 : entry true policyS740k15h16 15 16 23304 22649 5 613427 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_70 : entry true policyS740k15h16 15 16 22649 21909 5 604785 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_71 : entry true policyS740k15h16 15 16 21909 21081 5 594869 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_72 : entry true policyS740k15h16 15 16 21081 20132 5 583573 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_73 : entry true policyS740k15h16 15 16 20132 17770 4 570350 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_74 : entry true policyS740k15h16 15 16 17770 10963 4 536018 11382 22765 = true := by
  decide +kernel

private theorem partS740k15h16_75 : entry true policyS740k15h16 15 16 10963 0 3 421618 11382 22765 = true := by
  decide +kernel

private theorem chainS740k15h16_69 : ChainAt true policyS740k15h16 15 16 23304 11382 22765 :=
  ChainAt.cons partS740k15h16_69 (ChainAt.cons partS740k15h16_70 (ChainAt.cons partS740k15h16_71 (ChainAt.cons partS740k15h16_72 (ChainAt.cons partS740k15h16_73 (ChainAt.cons partS740k15h16_74 (ChainAt.endAt partS740k15h16_75))))))

private theorem chainS740k15h16_43 : ChainAt true policyS740k15h16 15 16 27699 0 22765 :=
  ChainAt.split (mid:=11382) (ChainAt.cons partS740k15h16_44 (ChainAt.cons partS740k15h16_45 (ChainAt.cons partS740k15h16_46 (ChainAt.cons partS740k15h16_47 (ChainAt.cons partS740k15h16_48 (ChainAt.cons partS740k15h16_49 (ChainAt.cons partS740k15h16_50 (ChainAt.cons partS740k15h16_51 (ChainAt.cons partS740k15h16_52 (ChainAt.cons partS740k15h16_53 (ChainAt.cons partS740k15h16_54 (chainS740k15h16_55)))))))))))) (ChainAt.cons partS740k15h16_58 (ChainAt.cons partS740k15h16_59 (ChainAt.cons partS740k15h16_60 (ChainAt.cons partS740k15h16_61 (ChainAt.cons partS740k15h16_62 (ChainAt.cons partS740k15h16_63 (ChainAt.cons partS740k15h16_64 (ChainAt.cons partS740k15h16_65 (ChainAt.cons partS740k15h16_66 (ChainAt.cons partS740k15h16_67 (ChainAt.cons partS740k15h16_68 (chainS740k15h16_69))))))))))))

private theorem chainS740k15h16_41 : ChainAt true policyS740k15h16 15 16 28333 0 22765 :=
  ChainAt.cons partS740k15h16_41 (ChainAt.cons partS740k15h16_42 (chainS740k15h16_43))

private theorem partS740k15h16_76 : entry true policyS740k15h16 15 16 33441 32566 4 734277 22765 45531 = true := by
  decide +kernel

private theorem partS740k15h16_77 : entry true policyS740k15h16 15 16 32566 31856 4 724645 22765 45531 = true := by
  decide +kernel

private theorem partS740k15h16_78 : entry true policyS740k15h16 15 16 31856 31292 4 716731 22765 45531 = true := by
  decide +kernel

private theorem partS740k15h16_79 : entry true policyS740k15h16 15 16 31292 30873 4 710383 22765 45531 = true := by
  decide +kernel

private theorem partS740k15h16_80 : entry true policyS740k15h16 15 16 30873 30604 4 705631 22765 45531 = true := by
  decide +kernel

private theorem partS740k15h16_82 : entry true policyS740k15h16 15 16 30604 29503 4 702561 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_83 : entry true policyS740k15h16 15 16 29503 28642 4 689859 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_84 : entry true policyS740k15h16 15 16 28642 27997 4 679759 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_85 : entry true policyS740k15h16 15 16 27997 27505 4 672095 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_86 : entry true policyS740k15h16 15 16 27505 27119 4 666187 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_87 : entry true policyS740k15h16 15 16 27119 26625 5 661515 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_88 : entry true policyS740k15h16 15 16 26625 26056 5 655489 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_89 : entry true policyS740k15h16 15 16 26056 25436 5 648477 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_90 : entry true policyS740k15h16 15 16 25436 24667 5 640749 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_91 : entry true policyS740k15h16 15 16 24667 23777 5 631031 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_92 : entry true policyS740k15h16 15 16 23777 22759 5 619593 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_93 : entry true policyS740k15h16 15 16 22759 21559 5 606245 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_94 : entry true policyS740k15h16 15 16 21559 20215 5 590121 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_95 : entry true policyS740k15h16 15 16 20215 17943 4 571518 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_96 : entry true policyS740k15h16 15 16 17943 11442 4 538606 22765 34148 = true := by
  decide +kernel

private theorem partS740k15h16_97 : entry true policyS740k15h16 15 16 11442 0 3 430670 22765 34148 = true := by
  decide +kernel

private theorem chainS740k15h16_95 : ChainAt true policyS740k15h16 15 16 20215 22765 34148 :=
  ChainAt.cons partS740k15h16_95 (ChainAt.cons partS740k15h16_96 (ChainAt.endAt partS740k15h16_97))

private theorem partS740k15h16_98 : entry true policyS740k15h16 15 16 30604 29510 4 702561 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_99 : entry true policyS740k15h16 15 16 29510 28595 4 689941 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_100 : entry true policyS740k15h16 15 16 28595 27752 5 679205 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_101 : entry true policyS740k15h16 15 16 27752 26728 5 669159 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_102 : entry true policyS740k15h16 15 16 26728 25312 5 656751 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_103 : entry true policyS740k15h16 15 16 25312 23538 5 639191 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_104 : entry true policyS740k15h16 15 16 23538 21314 5 616485 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_105 : entry true policyS740k15h16 15 16 21314 18542 5 586775 34148 45531 = true := by
  decide +kernel

private theorem partS740k15h16_106 : entry true policyS740k15h16 15 16 18542 11902 4 547478 34148 45531 = true := by
  decide +kernel

private theorem chainS740k15h16_107 : ChainAt true policyS740k15h16 15 16 11902 34148 45531 :=
  ChainAt.close (by decide +kernel : min 45531 (Maple.exteriorCost 11902) < 34148)

private theorem chainS740k15h16_81 : ChainAt true policyS740k15h16 15 16 30604 22765 45531 :=
  ChainAt.split (mid:=34148) (ChainAt.cons partS740k15h16_82 (ChainAt.cons partS740k15h16_83 (ChainAt.cons partS740k15h16_84 (ChainAt.cons partS740k15h16_85 (ChainAt.cons partS740k15h16_86 (ChainAt.cons partS740k15h16_87 (ChainAt.cons partS740k15h16_88 (ChainAt.cons partS740k15h16_89 (ChainAt.cons partS740k15h16_90 (ChainAt.cons partS740k15h16_91 (ChainAt.cons partS740k15h16_92 (ChainAt.cons partS740k15h16_93 (ChainAt.cons partS740k15h16_94 (chainS740k15h16_95)))))))))))))) (ChainAt.cons partS740k15h16_98 (ChainAt.cons partS740k15h16_99 (ChainAt.cons partS740k15h16_100 (ChainAt.cons partS740k15h16_101 (ChainAt.cons partS740k15h16_102 (ChainAt.cons partS740k15h16_103 (ChainAt.cons partS740k15h16_104 (ChainAt.cons partS740k15h16_105 (ChainAt.cons partS740k15h16_106 (chainS740k15h16_107))))))))))

private theorem chainS740k15h16_35 : ChainAt true policyS740k15h16 15 16 33441 0 45531 :=
  ChainAt.split (mid:=22765) (ChainAt.cons partS740k15h16_36 (ChainAt.cons partS740k15h16_37 (ChainAt.cons partS740k15h16_38 (ChainAt.cons partS740k15h16_39 (ChainAt.cons partS740k15h16_40 (chainS740k15h16_41)))))) (ChainAt.cons partS740k15h16_76 (ChainAt.cons partS740k15h16_77 (ChainAt.cons partS740k15h16_78 (ChainAt.cons partS740k15h16_79 (ChainAt.cons partS740k15h16_80 (chainS740k15h16_81))))))

private theorem chainS740k15h16_27 : ChainAt true policyS740k15h16 15 16 40463 0 45531 :=
  ChainAt.cons partS740k15h16_27 (ChainAt.cons partS740k15h16_28 (ChainAt.cons partS740k15h16_29 (ChainAt.cons partS740k15h16_30 (ChainAt.cons partS740k15h16_31 (ChainAt.cons partS740k15h16_32 (ChainAt.cons partS740k15h16_33 (ChainAt.cons partS740k15h16_34 (chainS740k15h16_35))))))))

private theorem partS740k15h16_108 : entry true policyS740k15h16 15 16 43458 41952 4 836665 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_109 : entry true policyS740k15h16 15 16 41952 40610 4 822089 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_110 : entry true policyS740k15h16 15 16 40610 39383 4 808879 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_111 : entry true policyS740k15h16 15 16 39383 38251 4 796609 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_112 : entry true policyS740k15h16 15 16 38251 37231 4 785117 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_113 : entry true policyS740k15h16 15 16 37231 36165 4 774615 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_114 : entry true policyS740k15h16 15 16 36165 35175 4 763485 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_115 : entry true policyS740k15h16 15 16 35175 34244 4 753001 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_116 : entry true policyS740k15h16 15 16 34244 33396 4 743007 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_117 : entry true policyS740k15h16 15 16 33396 32461 4 733785 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_118 : entry true policyS740k15h16 15 16 32461 31475 4 723479 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_119 : entry true policyS740k15h16 15 16 31475 30489 4 712449 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_120 : entry true policyS740k15h16 15 16 30489 29466 4 701245 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_121 : entry true policyS740k15h16 15 16 29466 27775 5 689429 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_122 : entry true policyS740k15h16 15 16 27775 25203 5 669435 45531 1000000 = true := by
  decide +kernel

private theorem partS740k15h16_123 : entry true policyS740k15h16 15 16 25203 21163 5 637821 45531 1000000 = true := by
  decide +kernel

private theorem chainS740k15h16_124 : ChainAt true policyS740k15h16 15 16 21163 45531 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21163) < 45531)

private theorem chainS740k15h16_123 : ChainAt true policyS740k15h16 15 16 25203 45531 1000000 :=
  ChainAt.cons partS740k15h16_123 (chainS740k15h16_124)

private theorem chainS740k15h16_109 : ChainAt true policyS740k15h16 15 16 41952 45531 1000000 :=
  ChainAt.cons partS740k15h16_109 (ChainAt.cons partS740k15h16_110 (ChainAt.cons partS740k15h16_111 (ChainAt.cons partS740k15h16_112 (ChainAt.cons partS740k15h16_113 (ChainAt.cons partS740k15h16_114 (ChainAt.cons partS740k15h16_115 (ChainAt.cons partS740k15h16_116 (ChainAt.cons partS740k15h16_117 (ChainAt.cons partS740k15h16_118 (ChainAt.cons partS740k15h16_119 (ChainAt.cons partS740k15h16_120 (ChainAt.cons partS740k15h16_121 (ChainAt.cons partS740k15h16_122 (chainS740k15h16_123))))))))))))))

private theorem chainS740k15h16_25 : ChainAt true policyS740k15h16 15 16 43458 0 1000000 :=
  ChainAt.split (mid:=45531) (ChainAt.cons partS740k15h16_26 (chainS740k15h16_27)) (ChainAt.cons partS740k15h16_108 (chainS740k15h16_109))

private theorem chainS740k15h16_13 : ChainAt true policyS740k15h16 15 16 52273 0 1000000 :=
  ChainAt.cons partS740k15h16_13 (ChainAt.cons partS740k15h16_14 (ChainAt.cons partS740k15h16_15 (ChainAt.cons partS740k15h16_16 (ChainAt.cons partS740k15h16_17 (ChainAt.cons partS740k15h16_18 (ChainAt.cons partS740k15h16_19 (ChainAt.cons partS740k15h16_20 (ChainAt.cons partS740k15h16_21 (ChainAt.cons partS740k15h16_22 (ChainAt.cons partS740k15h16_23 (ChainAt.cons partS740k15h16_24 (chainS740k15h16_25))))))))))))

private theorem coverS740k15h16 : Covers true policyS740k15h16 15 16 :=
  ChainAt.cons partS740k15h16_0 (ChainAt.cons partS740k15h16_1 (ChainAt.cons partS740k15h16_2 (ChainAt.cons partS740k15h16_3 (ChainAt.cons partS740k15h16_4 (ChainAt.cons partS740k15h16_5 (ChainAt.cons partS740k15h16_6 (ChainAt.cons partS740k15h16_7 (ChainAt.cons partS740k15h16_8 (ChainAt.cons partS740k15h16_9 (ChainAt.cons partS740k15h16_10 (ChainAt.cons partS740k15h16_11 (ChainAt.cons partS740k15h16_12 (chainS740k15h16_13)))))))))))))

theorem rangeS740k15h16 : Section true 740 799 15 16 :=
  section_of (p:=8567) (u:=96232) (P:=37902) coverS740k15h16 tollS740k15h16 gainS740k15h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
