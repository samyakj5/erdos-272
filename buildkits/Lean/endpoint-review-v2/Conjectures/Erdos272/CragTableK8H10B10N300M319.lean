module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 10 to 10. -/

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


private theorem part_1 : entry 300 319 10 8 8 10 1061643 1023724 27574 254000 227172 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 10 8 8 10 1061643 1023724 27574 227172 216081 0 2 956586 0 500000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 10 8 8 10 1061643 1023724 27574 216081 210379 0 2 933025 0 500000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 10 8 8 10 1061643 1023724 27574 210379 193003 0 2 920676 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 10 8 8 10 1061643 1023724 27574 193003 184739 0 2 881977 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 10 8 8 10 1061643 1023724 27574 184739 176054 0 2 862960 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 10 8 8 10 1061643 1023724 27574 176054 171414 0 2 842510 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 10 8 8 10 1061643 1023724 27574 171414 168012 0 2 831378 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 10 8 8 10 1061643 1023724 27574 168012 165181 0 2 823120 0 250000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 10 8 8 10 1061643 1023724 27574 165181 152675 0 2 816184 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 10 8 8 10 1061643 1023724 27574 152675 141437 0 2 784807 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 10 8 8 10 1061643 1023724 27574 141437 132157 0 2 755497 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 10 8 8 10 1061643 1023724 27574 132157 124366 0 2 730403 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 10 8 8 10 1061643 1023724 27574 124366 113534 0 2 708646 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 10 8 8 10 1061643 1023724 27574 113534 99925 0 2 677231 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 10 8 8 10 1061643 1023724 27574 99925 88718 0 2 635553 0 125000 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 10 8 8 10 1061643 1023724 27574 88718 81178 0 2 599046 0 125000 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 10 8 8 10 1061643 1023724 27574 81178 76201 0 2 573170 0 125000 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 10 8 8 10 1061643 1023724 27574 76201 73415 0 2 555425 0 125000 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 10 8 8 10 1061643 1023724 27574 73415 71811 0 2 545239 0 125000 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 10 8 8 10 1061643 1023724 27574 71811 65855 0 2 539286 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 10 8 8 10 1061643 1023724 27574 65855 62695 0 2 516579 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 10 8 8 10 1061643 1023724 27574 62695 61172 0 2 504114 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 10 8 8 10 1061643 1023724 27574 61172 54971 0 2 497994 0 31250 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 10 8 8 10 1061643 1023724 27574 54971 50654 0 3 472252 0 31250 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 10 8 8 10 1061643 1023724 27574 50654 46912 0 3 453463 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 10 8 8 10 1061643 1023724 27574 46912 43938 0 3 436518 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 10 8 8 10 1061643 1023724 27574 43938 41665 0 3 422562 0 31250 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 10 8 8 10 1061643 1023724 27574 41665 39740 0 3 411575 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 10 8 8 10 1061643 1023724 27574 39740 38406 0 3 402032 0 31250 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 10 8 8 10 1061643 1023724 27574 38406 34130 0 3 395283 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 10 8 8 10 1061643 1023724 27574 34130 31306 0 3 372821 0 15625 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 10 8 8 10 1061643 1023724 27574 31306 29266 0 3 357205 0 15625 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 10 8 8 10 1061643 1023724 27574 29266 28003 0 3 345481 0 15625 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 10 8 8 10 1061643 1023724 27574 28003 23843 2 3 338016 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 10 8 8 10 1061643 1023724 27574 23843 19739 2 3 312158 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 10 8 8 10 1061643 1023724 27574 19739 15763 2 3 284326 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 10 8 8 10 1061643 1023724 27574 15763 12110 2 3 254436 0 7812 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 10 8 8 10 1061643 1023724 27574 12110 8841 2 3 223425 0 7812 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 10 8 8 10 1061643 1023724 27574 8841 5808 2 3 191388 0 7812 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 10 8 8 10 1061643 1023724 27574 5808 3052 2 3 155755 0 7812 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 10 8 8 10 1061643 1023724 27574 3052 8 2 3 113824 0 7812 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 10 8 8 10 1061643 1023724 27574 8 0 3 3 8991 0 7812 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 10 8 8 10 1061643 1023724 27574 28003 26410 0 3 321709 7812 15625 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 10 8 8 10 1061643 1023724 27574 26410 22924 2 3 311275 7812 11718 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 10 8 8 10 1061643 1023724 27574 22924 19322 2 3 287069 7812 11718 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 10 8 8 10 1061643 1023724 27574 19322 15912 2 3 259592 7812 11718 = true := by
  decide +kernel

private theorem part_55 : entry 300 319 10 8 8 10 1061643 1023724 27574 15912 12741 2 3 230429 7812 11718 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 10 8 8 10 1061643 1023724 27574 12741 9807 2 3 199298 7812 11718 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 10 8 8 10 1061643 1023724 27574 9807 7049 2 3 164981 7812 11718 = true := by
  decide +kernel

private theorem part_58 : entry 300 319 10 8 8 10 1061643 1023724 27574 7049 4446 2 3 123543 7812 11718 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 10 8 8 10 1061643 1023724 27574 4446 349 2 3 58274 7812 11718 = true := by
  decide +kernel

private theorem chain_60 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 349 7812 11718 :=
  ChainAt.close (by decide +kernel : min 11718 (Maple.exteriorCost 349) < 7812)

private theorem chain_58 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 7049 7812 11718 :=
  ChainAt.cons part_58 (ChainAt.cons part_59 (chain_60))

private theorem part_61 : entry 300 319 10 8 8 10 1061643 1023724 27574 26410 24915 0 3 302004 11718 15625 = true := by
  decide +kernel

private theorem part_62 : entry 300 319 10 8 8 10 1061643 1023724 27574 24915 23477 2 3 291388 11718 15625 = true := by
  decide +kernel

private theorem part_63 : entry 300 319 10 8 8 10 1061643 1023724 27574 23477 22082 2 3 280777 11718 15625 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 10 8 8 10 1061643 1023724 27574 22082 20574 2 3 270061 11718 15625 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 10 8 8 10 1061643 1023724 27574 20574 18943 2 3 257946 11718 15625 = true := by
  decide +kernel

private theorem part_66 : entry 300 319 10 8 8 10 1061643 1023724 27574 18943 17263 2 3 244123 11718 15625 = true := by
  decide +kernel

private theorem part_67 : entry 300 319 10 8 8 10 1061643 1023724 27574 17263 15541 2 3 228953 11718 15625 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 10 8 8 10 1061643 1023724 27574 15541 13789 2 3 212195 11718 15625 = true := by
  decide +kernel

private theorem part_69 : entry 300 319 10 8 8 10 1061643 1023724 27574 13789 11949 2 3 193539 11718 15625 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 10 8 8 10 1061643 1023724 27574 11949 9962 2 3 171569 11718 15625 = true := by
  decide +kernel

private theorem part_71 : entry 300 319 10 8 8 10 1061643 1023724 27574 9962 7785 2 3 143697 11718 15625 = true := by
  decide +kernel

private theorem part_72 : entry 300 319 10 8 8 10 1061643 1023724 27574 7785 5233 2 3 103604 11718 15625 = true := by
  decide +kernel

private theorem chain_73 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 5233 11718 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 5233) < 11718)

private theorem chain_67 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 17263 11718 15625 :=
  ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (chain_73))))))

private theorem chain_51 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 26410 7812 15625 :=
  ChainAt.split (mid:=11718) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (chain_58))))))) (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (chain_67)))))))

private theorem chain_40 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 28003 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.endAt part_49))))))))) (ChainAt.cons part_50 (chain_51))

private theorem chain_39 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 29266 0 15625 :=
  ChainAt.cons part_39 (chain_40)

private theorem part_74 : entry 300 319 10 8 8 10 1061643 1023724 27574 38406 35566 0 3 369128 15625 31250 = true := by
  decide +kernel

private theorem part_75 : entry 300 319 10 8 8 10 1061643 1023724 27574 35566 33466 0 3 352513 15625 31250 = true := by
  decide +kernel

private theorem part_76 : entry 300 319 10 8 8 10 1061643 1023724 27574 33466 31795 0 3 339675 15625 31250 = true := by
  decide +kernel

private theorem part_78 : entry 300 319 10 8 8 10 1061643 1023724 27574 31795 29566 0 3 329079 15625 23437 = true := by
  decide +kernel

private theorem part_79 : entry 300 319 10 8 8 10 1061643 1023724 27574 29566 27895 0 3 314354 15625 23437 = true := by
  decide +kernel

private theorem part_81 : entry 300 319 10 8 8 10 1061643 1023724 27574 27895 26155 0 3 302815 15625 19531 = true := by
  decide +kernel

private theorem part_82 : entry 300 319 10 8 8 10 1061643 1023724 27574 26155 24971 0 3 290279 15625 19531 = true := by
  decide +kernel

private theorem part_83 : entry 300 319 10 8 8 10 1061643 1023724 27574 24971 24052 0 3 281406 15625 19531 = true := by
  decide +kernel

private theorem part_84 : entry 300 319 10 8 8 10 1061643 1023724 27574 24052 23370 2 3 274307 15625 19531 = true := by
  decide +kernel

private theorem part_85 : entry 300 319 10 8 8 10 1061643 1023724 27574 23370 22649 2 3 268908 15625 19531 = true := by
  decide +kernel

private theorem part_86 : entry 300 319 10 8 8 10 1061643 1023724 27574 22649 21861 2 3 263070 15625 19531 = true := by
  decide +kernel

private theorem part_87 : entry 300 319 10 8 8 10 1061643 1023724 27574 21861 20894 2 3 256527 15625 19531 = true := by
  decide +kernel

private theorem part_88 : entry 300 319 10 8 8 10 1061643 1023724 27574 20894 19907 2 3 248241 15625 19531 = true := by
  decide +kernel

private theorem part_89 : entry 300 319 10 8 8 10 1061643 1023724 27574 19907 18835 2 3 239464 15625 19531 = true := by
  decide +kernel

private theorem part_90 : entry 300 319 10 8 8 10 1061643 1023724 27574 18835 17702 2 3 229516 15625 19531 = true := by
  decide +kernel

private theorem part_91 : entry 300 319 10 8 8 10 1061643 1023724 27574 17702 16490 2 3 218464 15625 19531 = true := by
  decide +kernel

private theorem part_92 : entry 300 319 10 8 8 10 1061643 1023724 27574 16490 15190 2 3 205920 15625 19531 = true := by
  decide +kernel

private theorem part_93 : entry 300 319 10 8 8 10 1061643 1023724 27574 15190 13814 2 3 191453 15625 19531 = true := by
  decide +kernel

private theorem part_94 : entry 300 319 10 8 8 10 1061643 1023724 27574 13814 12255 2 3 174684 15625 19531 = true := by
  decide +kernel

private theorem part_95 : entry 300 319 10 8 8 10 1061643 1023724 27574 12255 10525 2 3 153176 15625 19531 = true := by
  decide +kernel

private theorem part_96 : entry 300 319 10 8 8 10 1061643 1023724 27574 10525 8450 2 3 124288 15625 19531 = true := by
  decide +kernel

private theorem part_97 : entry 300 319 10 8 8 10 1061643 1023724 27574 8450 4845 2 3 71819 15625 19531 = true := by
  decide +kernel

private theorem chain_98 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 4845 15625 19531 :=
  ChainAt.close (by decide +kernel : min 19531 (Maple.exteriorCost 4845) < 15625)

private theorem chain_97 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 8450 15625 19531 :=
  ChainAt.cons part_97 (chain_98)

private theorem chain_87 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 21861 15625 19531 :=
  ChainAt.cons part_87 (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (chain_97))))))))))

private theorem part_99 : entry 300 319 10 8 8 10 1061643 1023724 27574 27895 26134 0 3 292864 19531 23437 = true := by
  decide +kernel

private theorem part_100 : entry 300 319 10 8 8 10 1061643 1023724 27574 26134 24843 0 3 279489 19531 23437 = true := by
  decide +kernel

private theorem part_101 : entry 300 319 10 8 8 10 1061643 1023724 27574 24843 23868 0 3 269222 19531 23437 = true := by
  decide +kernel

private theorem part_102 : entry 300 319 10 8 8 10 1061643 1023724 27574 23868 23183 0 3 261175 19531 23437 = true := by
  decide +kernel

private theorem part_103 : entry 300 319 10 8 8 10 1061643 1023724 27574 23183 22618 0 3 255355 19531 23437 = true := by
  decide +kernel

private theorem part_104 : entry 300 319 10 8 8 10 1061643 1023724 27574 22618 22159 0 3 250443 19531 23437 = true := by
  decide +kernel

private theorem part_105 : entry 300 319 10 8 8 10 1061643 1023724 27574 22159 21753 2 3 246373 19531 23437 = true := by
  decide +kernel

private theorem part_106 : entry 300 319 10 8 8 10 1061643 1023724 27574 21753 21301 2 3 242710 19531 23437 = true := by
  decide +kernel

private theorem part_107 : entry 300 319 10 8 8 10 1061643 1023724 27574 21301 20774 2 3 238558 19531 23437 = true := by
  decide +kernel

private theorem part_108 : entry 300 319 10 8 8 10 1061643 1023724 27574 20774 20200 2 3 233615 19531 23437 = true := by
  decide +kernel

private theorem part_109 : entry 300 319 10 8 8 10 1061643 1023724 27574 20200 19584 2 3 228096 19531 23437 = true := by
  decide +kernel

private theorem part_110 : entry 300 319 10 8 8 10 1061643 1023724 27574 19584 18951 2 3 222002 19531 23437 = true := by
  decide +kernel

private theorem part_111 : entry 300 319 10 8 8 10 1061643 1023724 27574 18951 18178 2 3 215540 19531 23437 = true := by
  decide +kernel

private theorem part_112 : entry 300 319 10 8 8 10 1061643 1023724 27574 18178 17321 2 3 207342 19531 23437 = true := by
  decide +kernel

private theorem part_113 : entry 300 319 10 8 8 10 1061643 1023724 27574 17321 16293 2 3 197804 19531 23437 = true := by
  decide +kernel

private theorem part_114 : entry 300 319 10 8 8 10 1061643 1023724 27574 16293 15181 2 3 185627 19531 23437 = true := by
  decide +kernel

private theorem part_115 : entry 300 319 10 8 8 10 1061643 1023724 27574 15181 13922 2 3 171336 19531 23437 = true := by
  decide +kernel

private theorem part_116 : entry 300 319 10 8 8 10 1061643 1023724 27574 13922 12437 2 3 153278 19531 23437 = true := by
  decide +kernel

private theorem part_117 : entry 300 319 10 8 8 10 1061643 1023724 27574 12437 10634 2 3 128067 19531 23437 = true := by
  decide +kernel

private theorem part_118 : entry 300 319 10 8 8 10 1061643 1023724 27574 10634 7488 2 3 84958 19531 23437 = true := by
  decide +kernel

private theorem chain_119 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 7488 19531 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 7488) < 19531)

private theorem chain_115 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 15181 19531 23437 :=
  ChainAt.cons part_115 (ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (chain_119))))

private theorem chain_105 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 22159 19531 23437 :=
  ChainAt.cons part_105 (ChainAt.cons part_106 (ChainAt.cons part_107 (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (ChainAt.cons part_111 (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (chain_115))))))))))

private theorem chain_80 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 27895 15625 23437 :=
  ChainAt.split (mid:=19531) (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (chain_87))))))) (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (chain_105)))))))

private theorem part_120 : entry 300 319 10 8 8 10 1061643 1023724 27574 31795 27429 0 3 311122 23437 31250 = true := by
  decide +kernel

private theorem part_121 : entry 300 319 10 8 8 10 1061643 1023724 27574 27429 24038 0 3 278548 23437 31250 = true := by
  decide +kernel

private theorem part_122 : entry 300 319 10 8 8 10 1061643 1023724 27574 24038 21451 0 3 249992 23437 31250 = true := by
  decide +kernel

private theorem part_123 : entry 300 319 10 8 8 10 1061643 1023724 27574 21451 19381 0 3 225465 23437 31250 = true := by
  decide +kernel

private theorem part_124 : entry 300 319 10 8 8 10 1061643 1023724 27574 19381 17637 0 3 203405 23437 31250 = true := by
  decide +kernel

private theorem part_125 : entry 300 319 10 8 8 10 1061643 1023724 27574 17637 15728 2 3 182410 23437 31250 = true := by
  decide +kernel

private theorem part_126 : entry 300 319 10 8 8 10 1061643 1023724 27574 15728 13408 2 3 155563 23437 31250 = true := by
  decide +kernel

private theorem part_127 : entry 300 319 10 8 8 10 1061643 1023724 27574 13408 9285 2 3 112254 23437 31250 = true := by
  decide +kernel

private theorem chain_128 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 9285 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 9285) < 23437)

private theorem chain_77 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 31795 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_78 (ChainAt.cons part_79 (chain_80))) (ChainAt.cons part_120 (ChainAt.cons part_121 (ChainAt.cons part_122 (ChainAt.cons part_123 (ChainAt.cons part_124 (ChainAt.cons part_125 (ChainAt.cons part_126 (ChainAt.cons part_127 (chain_128)))))))))

private theorem chain_35 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 38406 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39)))) (ChainAt.cons part_74 (ChainAt.cons part_75 (ChainAt.cons part_76 (chain_77))))

private theorem chain_29 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 54971 0 31250 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))))))

private theorem part_129 : entry 300 319 10 8 8 10 1061643 1023724 27574 61172 57162 0 2 462562 31250 62500 = true := by
  decide +kernel

private theorem part_130 : entry 300 319 10 8 8 10 1061643 1023724 27574 57162 53628 0 3 443393 31250 62500 = true := by
  decide +kernel

private theorem part_131 : entry 300 319 10 8 8 10 1061643 1023724 27574 53628 50303 0 3 425722 31250 62500 = true := by
  decide +kernel

private theorem part_132 : entry 300 319 10 8 8 10 1061643 1023724 27574 50303 47030 0 3 408334 31250 62500 = true := by
  decide +kernel

private theorem part_133 : entry 300 319 10 8 8 10 1061643 1023724 27574 47030 44113 0 3 390389 31250 62500 = true := by
  decide +kernel

private theorem part_134 : entry 300 319 10 8 8 10 1061643 1023724 27574 44113 41107 0 3 373596 31250 62500 = true := by
  decide +kernel

private theorem part_135 : entry 300 319 10 8 8 10 1061643 1023724 27574 41107 38423 0 3 355372 31250 62500 = true := by
  decide +kernel

private theorem part_136 : entry 300 319 10 8 8 10 1061643 1023724 27574 38423 36170 0 3 338177 31250 62500 = true := by
  decide +kernel

private theorem part_137 : entry 300 319 10 8 8 10 1061643 1023724 27574 36170 34347 0 3 322953 31250 62500 = true := by
  decide +kernel

private theorem part_138 : entry 300 319 10 8 8 10 1061643 1023724 27574 34347 32821 0 3 310020 31250 62500 = true := by
  decide +kernel

private theorem part_139 : entry 300 319 10 8 8 10 1061643 1023724 27574 32821 31498 0 3 298707 31250 62500 = true := by
  decide +kernel

private theorem part_141 : entry 300 319 10 8 8 10 1061643 1023724 27574 31498 28395 0 3 288491 31250 46875 = true := by
  decide +kernel

private theorem part_142 : entry 300 319 10 8 8 10 1061643 1023724 27574 28395 25663 0 3 262744 31250 46875 = true := by
  decide +kernel

private theorem part_143 : entry 300 319 10 8 8 10 1061643 1023724 27574 25663 23335 0 3 237386 31250 46875 = true := by
  decide +kernel

private theorem part_144 : entry 300 319 10 8 8 10 1061643 1023724 27574 23335 21244 0 3 212956 31250 46875 = true := by
  decide +kernel

private theorem part_145 : entry 300 319 10 8 8 10 1061643 1023724 27574 21244 18752 0 3 187727 31250 46875 = true := by
  decide +kernel

private theorem part_146 : entry 300 319 10 8 8 10 1061643 1023724 27574 18752 15696 0 3 150708 31250 46875 = true := by
  decide +kernel

private theorem part_147 : entry 300 319 10 8 8 10 1061643 1023724 27574 15696 10798 2 3 70089 31250 46875 = true := by
  decide +kernel

private theorem chain_148 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 10798 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 10798) < 31250)

private theorem part_149 : entry 300 319 10 8 8 10 1061643 1023724 27574 31498 25443 0 3 235788 46875 62500 = true := by
  decide +kernel

private theorem part_150 : entry 300 319 10 8 8 10 1061643 1023724 27574 25443 18973 0 3 151300 46875 62500 = true := by
  decide +kernel

private theorem chain_151 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 18973 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 18973) < 46875)

private theorem chain_140 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 31498 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_141 (ChainAt.cons part_142 (ChainAt.cons part_143 (ChainAt.cons part_144 (ChainAt.cons part_145 (ChainAt.cons part_146 (ChainAt.cons part_147 (chain_148)))))))) (ChainAt.cons part_149 (ChainAt.cons part_150 (chain_151)))

private theorem chain_130 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 57162 31250 62500 :=
  ChainAt.cons part_130 (ChainAt.cons part_131 (ChainAt.cons part_132 (ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (ChainAt.cons part_137 (ChainAt.cons part_138 (ChainAt.cons part_139 (chain_140))))))))))

private theorem chain_27 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 61172 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_28 (chain_29)) (ChainAt.cons part_129 (chain_130))

private theorem part_152 : entry 300 319 10 8 8 10 1061643 1023724 27574 71811 64045 0 2 473450 62500 125000 = true := by
  decide +kernel

private theorem part_153 : entry 300 319 10 8 8 10 1061643 1023724 27574 64045 60355 0 2 433375 62500 125000 = true := by
  decide +kernel

private theorem part_154 : entry 300 319 10 8 8 10 1061643 1023724 27574 60355 57205 0 3 412715 62500 125000 = true := by
  decide +kernel

private theorem part_155 : entry 300 319 10 8 8 10 1061643 1023724 27574 57205 53892 0 3 394051 62500 125000 = true := by
  decide +kernel

private theorem part_156 : entry 300 319 10 8 8 10 1061643 1023724 27574 53892 50148 0 3 373201 62500 125000 = true := by
  decide +kernel

private theorem part_157 : entry 300 319 10 8 8 10 1061643 1023724 27574 50148 45320 0 3 347789 62500 125000 = true := by
  decide +kernel

private theorem part_158 : entry 300 319 10 8 8 10 1061643 1023724 27574 45320 39183 0 3 311163 62500 125000 = true := by
  decide +kernel

private theorem part_159 : entry 300 319 10 8 8 10 1061643 1023724 27574 39183 31291 0 3 254615 62500 125000 = true := by
  decide +kernel

private theorem part_160 : entry 300 319 10 8 8 10 1061643 1023724 27574 31291 21290 0 3 129633 62500 125000 = true := by
  decide +kernel

private theorem chain_161 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 21290 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21290) < 62500)

private theorem chain_157 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 50148 62500 125000 :=
  ChainAt.cons part_157 (ChainAt.cons part_158 (ChainAt.cons part_159 (ChainAt.cons part_160 (chain_161))))

private theorem chain_23 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 71811 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (chain_27)))) (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (chain_157))))))

private theorem chain_19 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 88718 0 125000 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (chain_23))))

private theorem part_162 : entry 300 319 10 8 8 10 1061643 1023724 27574 165181 146974 0 2 781289 125000 250000 = true := by
  decide +kernel

private theorem part_163 : entry 300 319 10 8 8 10 1061643 1023724 27574 146974 124867 0 2 722911 125000 250000 = true := by
  decide +kernel

private theorem part_164 : entry 300 319 10 8 8 10 1061643 1023724 27574 124867 103715 0 2 643206 125000 250000 = true := by
  decide +kernel

private theorem part_165 : entry 300 319 10 8 8 10 1061643 1023724 27574 103715 86508 0 2 553170 125000 250000 = true := by
  decide +kernel

private theorem part_166 : entry 300 319 10 8 8 10 1061643 1023724 27574 86508 72452 0 2 462486 125000 250000 = true := by
  decide +kernel

private theorem part_167 : entry 300 319 10 8 8 10 1061643 1023724 27574 72452 58776 0 3 363777 125000 250000 = true := by
  decide +kernel

private theorem part_168 : entry 300 319 10 8 8 10 1061643 1023724 27574 58776 36685 0 3 155335 125000 250000 = true := by
  decide +kernel

private theorem chain_169 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 36685 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 36685) < 125000)

private theorem chain_11 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 165181 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19)))))))) (ChainAt.cons part_162 (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (ChainAt.cons part_167 (ChainAt.cons part_168 (chain_169))))))))

private theorem chain_9 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 171414 0 250000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11))

private theorem part_170 : entry 300 319 10 8 8 10 1061643 1023724 27574 210379 180323 0 2 888957 250000 500000 = true := by
  decide +kernel

private theorem part_171 : entry 300 319 10 8 8 10 1061643 1023724 27574 180323 159870 0 2 786056 250000 500000 = true := by
  decide +kernel

private theorem part_172 : entry 300 319 10 8 8 10 1061643 1023724 27574 159870 129923 0 2 702756 250000 500000 = true := by
  decide +kernel

private theorem part_173 : entry 300 319 10 8 8 10 1061643 1023724 27574 129923 94530 0 2 540026 250000 500000 = true := by
  decide +kernel

private theorem chain_174 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 94530 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 94530) < 250000)

private theorem chain_4 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 210379 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))))) (ChainAt.cons part_170 (ChainAt.cons part_171 (ChainAt.cons part_172 (ChainAt.cons part_173 (chain_174)))))

private theorem part_175 : entry 300 319 10 8 8 10 1061643 1023724 27574 254000 200743 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_176 : entry 300 319 10 8 8 10 1061643 1023724 27574 200743 144313 0 2 733491 500000 1000000 = true := by
  decide +kernel

private theorem chain_177 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 144313 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 144313) < 500000)

private theorem chain_0 : ChainAt 300 319 10 8 8 10 1061643 1023724 27574 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4)))) (ChainAt.cons part_175 (ChainAt.cons part_176 (chain_177)))

private theorem covered : Covers 300 319 10 8 8 10 1061643 1023724 27574 :=
  chain_0

private theorem checked : verify 300 8 10 10 1061643 1023724 27574 20 = true := by
  decide +kernel

theorem closeK8H10B10N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 10 ≤ B.card) (hu : B.card ≤ 10) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 10) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
