module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 11 to 11. -/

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


private theorem part_0 : entry 300 319 11 8 8 11 1058454 1052297 30591 254000 238892 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 11 8 8 11 1058454 1052297 30591 238892 222924 0 2 980866 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 11 8 8 11 1058454 1052297 30591 222924 208386 0 2 947631 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 11 8 8 11 1058454 1052297 30591 208386 196552 0 2 916321 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 11 8 8 11 1058454 1052297 30591 196552 188245 0 2 890018 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 11 8 8 11 1058454 1052297 30591 188245 183176 0 2 871079 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 11 8 8 11 1058454 1052297 30591 183176 175065 0 2 859316 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 11 8 8 11 1058454 1052297 30591 175065 169073 0 2 840150 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 11 8 8 11 1058454 1052297 30591 169073 162246 0 2 825704 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 11 8 8 11 1058454 1052297 30591 162246 157127 0 2 808930 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 11 8 8 11 1058454 1052297 30591 157127 152430 0 2 796119 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 11 8 8 11 1058454 1052297 30591 152430 148284 0 2 784180 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 11 8 8 11 1058454 1052297 30591 148284 146272 0 2 773488 0 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 11 8 8 11 1058454 1052297 30591 146272 143240 0 2 768245 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 11 8 8 11 1058454 1052297 30591 143240 141073 0 2 760276 0 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 11 8 8 11 1058454 1052297 30591 141073 138273 0 2 754528 0 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 11 8 8 11 1058454 1052297 30591 138273 136910 0 2 747036 0 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 11 8 8 11 1058454 1052297 30591 136910 134781 0 2 743362 0 1000000 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 11 8 8 11 1058454 1052297 30591 134781 120852 0 2 737585 0 160561 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 11 8 8 11 1058454 1052297 30591 120852 103255 0 2 698610 0 160561 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 11 8 8 11 1058454 1052297 30591 103255 88086 0 2 646001 0 160561 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 11 8 8 11 1058454 1052297 30591 88086 78787 0 2 596920 0 160561 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 11 8 8 11 1058454 1052297 30591 78787 73575 0 2 564715 0 160561 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 11 8 8 11 1058454 1052297 30591 73575 70837 0 2 545829 0 160561 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 11 8 8 11 1058454 1052297 30591 70837 69259 0 2 535639 0 160561 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 11 8 8 11 1058454 1052297 30591 69259 68046 0 2 529677 0 160561 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 11 8 8 11 1058454 1052297 30591 68046 62219 0 3 525047 0 73440 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 11 8 8 11 1058454 1052297 30591 62219 58000 0 3 502209 0 73440 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 11 8 8 11 1058454 1052297 30591 58000 54190 0 3 484998 0 73440 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 11 8 8 11 1058454 1052297 30591 54190 51416 0 3 468909 0 73440 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 11 8 8 11 1058454 1052297 30591 51416 48937 0 3 456836 0 73440 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 11 8 8 11 1058454 1052297 30591 48937 47480 0 3 445769 0 73440 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 11 8 8 11 1058454 1052297 30591 47480 40768 0 3 439133 0 36720 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 11 8 8 11 1058454 1052297 30591 40768 36644 0 3 407156 0 36720 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 11 8 8 11 1058454 1052297 30591 36644 34264 0 3 386187 0 36720 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 11 8 8 11 1058454 1052297 30591 34264 32823 0 3 373545 0 36720 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 11 8 8 11 1058454 1052297 30591 32823 29223 0 3 365677 0 18360 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 11 8 8 11 1058454 1052297 30591 29223 27199 0 3 345229 0 18360 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 11 8 8 11 1058454 1052297 30591 27199 25704 2 3 333177 0 18360 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 11 8 8 11 1058454 1052297 30591 25704 24423 2 3 323984 0 18360 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 11 8 8 11 1058454 1052297 30591 24423 18700 2 3 315892 0 9180 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 11 8 8 11 1058454 1052297 30591 18700 13692 2 3 276830 0 9180 = true := by
  decide +kernel

private theorem part_47 : entry 300 319 11 8 8 11 1058454 1052297 30591 13692 9626 2 3 237360 0 9180 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 11 8 8 11 1058454 1052297 30591 9626 6322 2 3 199559 0 9180 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 11 8 8 11 1058454 1052297 30591 6322 3547 2 3 162357 0 9180 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 11 8 8 11 1058454 1052297 30591 3547 205 2 4 122448 0 9180 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 11 8 8 11 1058454 1052297 30591 205 0 3 4 31970 0 9180 = true := by
  decide +kernel

private theorem chain_49 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 6322 0 9180 :=
  ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.endAt part_51))

private theorem part_52 : entry 300 319 11 8 8 11 1058454 1052297 30591 24423 22269 2 3 294323 9180 18360 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 11 8 8 11 1058454 1052297 30591 22269 20125 2 3 278598 9180 18360 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 11 8 8 11 1058454 1052297 30591 20125 18160 2 3 261962 9180 18360 = true := by
  decide +kernel

private theorem part_55 : entry 300 319 11 8 8 11 1058454 1052297 30591 18160 16373 2 3 245676 9180 18360 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 11 8 8 11 1058454 1052297 30591 16373 14688 2 3 229808 9180 18360 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 11 8 8 11 1058454 1052297 30591 14688 13083 2 3 213702 9180 18360 = true := by
  decide +kernel

private theorem part_58 : entry 300 319 11 8 8 11 1058454 1052297 30591 13083 11551 2 3 197058 9180 18360 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 11 8 8 11 1058454 1052297 30591 11551 10016 2 3 179632 9180 18360 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 11 8 8 11 1058454 1052297 30591 10016 8512 2 3 160123 9180 18360 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 11 8 8 11 1058454 1052297 30591 8512 6645 2 3 138102 9180 18360 = true := by
  decide +kernel

private theorem part_62 : entry 300 319 11 8 8 11 1058454 1052297 30591 6645 3383 2 4 103642 9180 18360 = true := by
  decide +kernel

private theorem chain_63 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 3383 9180 18360 :=
  ChainAt.close (by decide +kernel : min 18360 (Maple.exteriorCost 3383) < 9180)

private theorem chain_56 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 16373 9180 18360 :=
  ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (chain_63)))))))

private theorem chain_44 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 24423 0 18360 :=
  ChainAt.split (mid:=9180) (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (chain_49))))) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (chain_56)))))

private theorem part_64 : entry 300 319 11 8 8 11 1058454 1052297 30591 32823 30192 0 3 329768 18360 36720 = true := by
  decide +kernel

private theorem part_65 : entry 300 319 11 8 8 11 1058454 1052297 30591 30192 28502 0 3 312186 18360 36720 = true := by
  decide +kernel

private theorem part_67 : entry 300 319 11 8 8 11 1058454 1052297 30591 28502 26290 0 3 300307 18360 27540 = true := by
  decide +kernel

private theorem part_68 : entry 300 319 11 8 8 11 1058454 1052297 30591 26290 24907 0 3 283948 18360 27540 = true := by
  decide +kernel

private theorem part_70 : entry 300 319 11 8 8 11 1058454 1052297 30591 24907 22810 2 3 273180 18360 22950 = true := by
  decide +kernel

private theorem part_71 : entry 300 319 11 8 8 11 1058454 1052297 30591 22810 20803 2 3 255910 18360 22950 = true := by
  decide +kernel

private theorem part_72 : entry 300 319 11 8 8 11 1058454 1052297 30591 20803 18860 2 3 238095 18360 22950 = true := by
  decide +kernel

private theorem part_73 : entry 300 319 11 8 8 11 1058454 1052297 30591 18860 16914 2 3 219323 18360 22950 = true := by
  decide +kernel

private theorem part_74 : entry 300 319 11 8 8 11 1058454 1052297 30591 16914 14893 2 3 198536 18360 22950 = true := by
  decide +kernel

private theorem part_75 : entry 300 319 11 8 8 11 1058454 1052297 30591 14893 12791 2 3 173974 18360 22950 = true := by
  decide +kernel

private theorem part_76 : entry 300 319 11 8 8 11 1058454 1052297 30591 12791 10473 2 3 143272 18360 22950 = true := by
  decide +kernel

private theorem part_77 : entry 300 319 11 8 8 11 1058454 1052297 30591 10473 7263 2 3 95918 18360 22950 = true := by
  decide +kernel

private theorem chain_78 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 7263 18360 22950 :=
  ChainAt.close (by decide +kernel : min 22950 (Maple.exteriorCost 7263) < 18360)

private theorem chain_73 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 18860 18360 22950 :=
  ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (chain_78)))))

private theorem part_79 : entry 300 319 11 8 8 11 1058454 1052297 30591 24907 23433 0 3 259211 22950 27540 = true := by
  decide +kernel

private theorem part_80 : entry 300 319 11 8 8 11 1058454 1052297 30591 23433 22052 2 3 246191 22950 27540 = true := by
  decide +kernel

private theorem part_81 : entry 300 319 11 8 8 11 1058454 1052297 30591 22052 20613 2 3 233250 22950 27540 = true := by
  decide +kernel

private theorem part_82 : entry 300 319 11 8 8 11 1058454 1052297 30591 20613 19103 2 3 218843 22950 27540 = true := by
  decide +kernel

private theorem part_83 : entry 300 319 11 8 8 11 1058454 1052297 30591 19103 17487 2 3 202463 22950 27540 = true := by
  decide +kernel

private theorem part_84 : entry 300 319 11 8 8 11 1058454 1052297 30591 17487 15671 2 3 183048 22950 27540 = true := by
  decide +kernel

private theorem part_85 : entry 300 319 11 8 8 11 1058454 1052297 30591 15671 13673 2 3 157855 22950 27540 = true := by
  decide +kernel

private theorem part_86 : entry 300 319 11 8 8 11 1058454 1052297 30591 13673 11304 2 3 122818 22950 27540 = true := by
  decide +kernel

private theorem chain_87 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 11304 22950 27540 :=
  ChainAt.close (by decide +kernel : min 27540 (Maple.exteriorCost 11304) < 22950)

private theorem chain_82 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 20613 22950 27540 :=
  ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (chain_87)))))

private theorem chain_69 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 24907 18360 27540 :=
  ChainAt.split (mid:=22950) (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (chain_73)))) (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (chain_82))))

private theorem part_88 : entry 300 319 11 8 8 11 1058454 1052297 30591 28502 24062 0 3 275183 27540 36720 = true := by
  decide +kernel

private theorem part_89 : entry 300 319 11 8 8 11 1058454 1052297 30591 24062 20997 0 3 235634 27540 36720 = true := by
  decide +kernel

private theorem part_90 : entry 300 319 11 8 8 11 1058454 1052297 30591 20997 18660 0 3 203114 27540 36720 = true := by
  decide +kernel

private theorem part_91 : entry 300 319 11 8 8 11 1058454 1052297 30591 18660 16070 2 3 173417 27540 36720 = true := by
  decide +kernel

private theorem part_92 : entry 300 319 11 8 8 11 1058454 1052297 30591 16070 11901 2 3 130667 27540 36720 = true := by
  decide +kernel

private theorem chain_93 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 11901 27540 36720 :=
  ChainAt.close (by decide +kernel : min 36720 (Maple.exteriorCost 11901) < 27540)

private theorem chain_66 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 28502 18360 36720 :=
  ChainAt.split (mid:=27540) (ChainAt.cons part_67 (ChainAt.cons part_68 (chain_69))) (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (chain_93))))))

private theorem chain_39 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 32823 0 36720 :=
  ChainAt.split (mid:=18360) (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (chain_44))))) (ChainAt.cons part_64 (ChainAt.cons part_65 (chain_66)))

private theorem part_94 : entry 300 319 11 8 8 11 1058454 1052297 30591 47480 40481 0 3 383316 36720 73440 = true := by
  decide +kernel

private theorem part_95 : entry 300 319 11 8 8 11 1058454 1052297 30591 40481 35527 0 3 339775 36720 73440 = true := by
  decide +kernel

private theorem part_96 : entry 300 319 11 8 8 11 1058454 1052297 30591 35527 32159 0 3 304661 36720 73440 = true := by
  decide +kernel

private theorem part_97 : entry 300 319 11 8 8 11 1058454 1052297 30591 32159 29109 0 3 277845 36720 73440 = true := by
  decide +kernel

private theorem part_98 : entry 300 319 11 8 8 11 1058454 1052297 30591 29109 25500 0 3 250636 36720 73440 = true := by
  decide +kernel

private theorem part_99 : entry 300 319 11 8 8 11 1058454 1052297 30591 25500 21902 0 3 212995 36720 73440 = true := by
  decide +kernel

private theorem part_100 : entry 300 319 11 8 8 11 1058454 1052297 30591 21902 17856 0 3 164619 36720 73440 = true := by
  decide +kernel

private theorem chain_101 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 17856 36720 73440 :=
  ChainAt.close (by decide +kernel : min 73440 (Maple.exteriorCost 17856) < 36720)

private theorem chain_98 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 29109 36720 73440 :=
  ChainAt.cons part_98 (ChainAt.cons part_99 (ChainAt.cons part_100 (chain_101)))

private theorem chain_34 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 47480 0 73440 :=
  ChainAt.split (mid:=36720) (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))))) (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (chain_98)))))

private theorem chain_29 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 62219 0 73440 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (chain_34)))))

private theorem part_102 : entry 300 319 11 8 8 11 1058454 1052297 30591 68046 57375 0 3 438296 73440 160561 = true := by
  decide +kernel

private theorem part_103 : entry 300 319 11 8 8 11 1058454 1052297 30591 57375 46203 0 3 373445 73440 160561 = true := by
  decide +kernel

private theorem part_104 : entry 300 319 11 8 8 11 1058454 1052297 30591 46203 34616 0 3 284922 73440 160561 = true := by
  decide +kernel

private theorem chain_105 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 34616 73440 160561 :=
  ChainAt.close (by decide +kernel : min 160561 (Maple.exteriorCost 34616) < 73440)

private theorem chain_103 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 57375 73440 160561 :=
  ChainAt.cons part_103 (ChainAt.cons part_104 (chain_105))

private theorem chain_27 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 68046 0 160561 :=
  ChainAt.split (mid:=73440) (ChainAt.cons part_28 (chain_29)) (ChainAt.cons part_102 (chain_103))

private theorem chain_19 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 134781 0 160561 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (chain_27))))))))

private theorem part_106 : entry 300 319 11 8 8 11 1058454 1052297 30591 134781 102537 0 2 657638 160561 1000000 = true := by
  decide +kernel

private theorem part_107 : entry 300 319 11 8 8 11 1058454 1052297 30591 102537 76297 0 2 502726 160561 1000000 = true := by
  decide +kernel

private theorem part_108 : entry 300 319 11 8 8 11 1058454 1052297 30591 76297 45976 0 3 263122 160561 1000000 = true := by
  decide +kernel

private theorem chain_109 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 45976 160561 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 45976) < 160561)

private theorem chain_106 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 134781 160561 1000000 :=
  ChainAt.cons part_106 (ChainAt.cons part_107 (ChainAt.cons part_108 (chain_109)))

private theorem chain_18 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 134781 0 1000000 :=
  ChainAt.split (mid:=160561) (chain_19) (chain_106)

private theorem chain_9 : ChainAt 300 319 11 8 8 11 1058454 1052297 30591 162246 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18)))))))))

private theorem covered : Covers 300 319 11 8 8 11 1058454 1052297 30591 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 8 11 11 1058454 1052297 30591 20 = true := by
  decide +kernel

theorem closeK8H11B11N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 11 ≤ B.card) (hu : B.card ≤ 11) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 11) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
