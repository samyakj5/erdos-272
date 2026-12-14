module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 9 to 9. -/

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


private theorem part_1 : entry 320 339 9 8 8 9 1066610 1016450 23128 254000 245690 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 9 8 8 9 1066610 1016450 23128 245690 244305 0 2 994677 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 9 8 8 9 1066610 1016450 23128 244305 225324 0 2 991879 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 9 8 8 9 1066610 1016450 23128 225324 215289 0 2 952701 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 9 8 8 9 1066610 1016450 23128 215289 209778 0 2 931319 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 9 8 8 9 1066610 1016450 23128 209778 207073 0 2 919365 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 9 8 8 9 1066610 1016450 23128 207073 195409 0 2 913440 0 125000 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 9 8 8 9 1066610 1016450 23128 195409 187663 0 2 887436 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 9 8 8 9 1066610 1016450 23128 187663 183828 0 2 869736 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 9 8 8 9 1066610 1016450 23128 183828 178872 0 2 860838 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 9 8 8 9 1066610 1016450 23128 178872 175048 0 2 849200 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 9 8 8 9 1066610 1016450 23128 175048 173511 0 2 840109 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 9 8 8 9 1066610 1016450 23128 173511 170926 0 2 836428 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 9 8 8 9 1066610 1016450 23128 170926 158252 0 2 830198 0 62500 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 9 8 8 9 1066610 1016450 23128 158252 146643 0 2 798952 0 62500 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 9 8 8 9 1066610 1016450 23128 146643 136692 0 2 769214 0 62500 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 9 8 8 9 1066610 1016450 23128 136692 127390 0 2 742772 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 9 8 8 9 1066610 1016450 23128 127390 118593 0 2 717169 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 9 8 8 9 1066610 1016450 23128 118593 105350 0 2 692081 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 9 8 8 9 1066610 1016450 23128 105350 91709 0 2 652488 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 320 339 9 8 8 9 1066610 1016450 23128 91709 78829 0 2 609004 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 9 8 8 9 1066610 1016450 23128 78829 68808 0 2 564865 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 9 8 8 9 1066610 1016450 23128 68808 62062 0 2 527960 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 9 8 8 9 1066610 1016450 23128 62062 57909 0 2 501579 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 9 8 8 9 1066610 1016450 23128 57909 55106 0 2 484620 0 62500 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 9 8 8 9 1066610 1016450 23128 55106 53410 0 2 472828 0 62500 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 9 8 8 9 1066610 1016450 23128 53410 47677 0 2 465547 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 9 8 8 9 1066610 1016450 23128 47677 44538 0 2 440036 0 31250 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 9 8 8 9 1066610 1016450 23128 44538 42817 0 2 425415 0 31250 = true := by
  decide +kernel

private theorem part_35 : entry 320 339 9 8 8 9 1066610 1016450 23128 42817 39021 0 2 417180 0 15625 = true := by
  decide +kernel

private theorem part_36 : entry 320 339 9 8 8 9 1066610 1016450 23128 39021 36294 0 3 398409 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 320 339 9 8 8 9 1066610 1016450 23128 36294 33812 0 3 384354 0 15625 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 9 8 8 9 1066610 1016450 23128 33812 31181 0 3 371095 0 15625 = true := by
  decide +kernel

private theorem part_39 : entry 320 339 9 8 8 9 1066610 1016450 23128 31181 28484 0 3 356497 0 15625 = true := by
  decide +kernel

private theorem part_40 : entry 320 339 9 8 8 9 1066610 1016450 23128 28484 25820 0 3 340879 0 15625 = true := by
  decide +kernel

private theorem part_41 : entry 320 339 9 8 8 9 1066610 1016450 23128 25820 23104 0 3 324707 0 15625 = true := by
  decide +kernel

private theorem part_42 : entry 320 339 9 8 8 9 1066610 1016450 23128 23104 20735 0 3 307335 0 15625 = true := by
  decide +kernel

private theorem part_43 : entry 320 339 9 8 8 9 1066610 1016450 23128 20735 18544 0 3 291328 0 15625 = true := by
  decide +kernel

private theorem part_44 : entry 320 339 9 8 8 9 1066610 1016450 23128 18544 16085 2 3 275687 0 15625 = true := by
  decide +kernel

private theorem part_45 : entry 320 339 9 8 8 9 1066610 1016450 23128 16085 13273 2 3 256988 0 15625 = true := by
  decide +kernel

private theorem part_46 : entry 320 339 9 8 8 9 1066610 1016450 23128 13273 9994 2 3 233752 0 15625 = true := by
  decide +kernel

private theorem part_47 : entry 320 339 9 8 8 9 1066610 1016450 23128 9994 6129 2 3 203274 0 15625 = true := by
  decide +kernel

private theorem part_48 : entry 320 339 9 8 8 9 1066610 1016450 23128 6129 835 2 3 159910 0 15625 = true := by
  decide +kernel

private theorem part_49 : entry 320 339 9 8 8 9 1066610 1016450 23128 835 0 3 3 61127 0 15625 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 31181 0 15625 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.endAt part_49))))))))))

private theorem part_50 : entry 320 339 9 8 8 9 1066610 1016450 23128 42817 40973 0 2 393475 15625 31250 = true := by
  decide +kernel

private theorem part_51 : entry 320 339 9 8 8 9 1066610 1016450 23128 40973 39327 0 3 383495 15625 31250 = true := by
  decide +kernel

private theorem part_52 : entry 320 339 9 8 8 9 1066610 1016450 23128 39327 37353 0 3 374350 15625 31250 = true := by
  decide +kernel

private theorem part_53 : entry 320 339 9 8 8 9 1066610 1016450 23128 37353 35509 0 3 363061 15625 31250 = true := by
  decide +kernel

private theorem part_54 : entry 320 339 9 8 8 9 1066610 1016450 23128 35509 33398 0 3 352171 15625 31250 = true := by
  decide +kernel

private theorem part_55 : entry 320 339 9 8 8 9 1066610 1016450 23128 33398 31019 0 3 339250 15625 31250 = true := by
  decide +kernel

private theorem part_56 : entry 320 339 9 8 8 9 1066610 1016450 23128 31019 28529 0 3 324033 15625 31250 = true := by
  decide +kernel

private theorem part_57 : entry 320 339 9 8 8 9 1066610 1016450 23128 28529 26186 0 3 307248 15625 31250 = true := by
  decide +kernel

private theorem part_58 : entry 320 339 9 8 8 9 1066610 1016450 23128 26186 23682 0 3 290507 15625 31250 = true := by
  decide +kernel

private theorem part_59 : entry 320 339 9 8 8 9 1066610 1016450 23128 23682 21121 0 3 271392 15625 31250 = true := by
  decide +kernel

private theorem part_60 : entry 320 339 9 8 8 9 1066610 1016450 23128 21121 18560 0 3 250213 15625 31250 = true := by
  decide +kernel

private theorem part_61 : entry 320 339 9 8 8 9 1066610 1016450 23128 18560 15897 0 3 226888 15625 31250 = true := by
  decide +kernel

private theorem part_62 : entry 320 339 9 8 8 9 1066610 1016450 23128 15897 13214 0 3 199465 15625 31250 = true := by
  decide +kernel

private theorem part_63 : entry 320 339 9 8 8 9 1066610 1016450 23128 13214 9324 2 3 166777 15625 31250 = true := by
  decide +kernel

private theorem part_64 : entry 320 339 9 8 8 9 1066610 1016450 23128 9324 1299 2 3 98270 15625 31250 = true := by
  decide +kernel

private theorem chain_65 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 1299 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 1299) < 15625)

private theorem chain_64 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 9324 15625 31250 :=
  ChainAt.cons part_64 (chain_65)

private theorem chain_54 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 35509 15625 31250 :=
  ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (chain_64))))))))))

private theorem chain_34 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 42817 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))))) (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (chain_54)))))

private theorem part_66 : entry 320 339 9 8 8 9 1066610 1016450 23128 53410 48780 0 2 424606 31250 62500 = true := by
  decide +kernel

private theorem part_67 : entry 320 339 9 8 8 9 1066610 1016450 23128 48780 46037 0 2 400093 31250 62500 = true := by
  decide +kernel

private theorem part_68 : entry 320 339 9 8 8 9 1066610 1016450 23128 46037 44453 0 2 384762 31250 62500 = true := by
  decide +kernel

private theorem part_70 : entry 320 339 9 8 8 9 1066610 1016450 23128 44453 41849 0 2 375596 31250 46875 = true := by
  decide +kernel

private theorem part_71 : entry 320 339 9 8 8 9 1066610 1016450 23128 41849 38849 0 3 359965 31250 46875 = true := by
  decide +kernel

private theorem part_72 : entry 320 339 9 8 8 9 1066610 1016450 23128 38849 35459 0 3 340971 31250 46875 = true := by
  decide +kernel

private theorem part_73 : entry 320 339 9 8 8 9 1066610 1016450 23128 35459 31806 0 3 317979 31250 46875 = true := by
  decide +kernel

private theorem part_74 : entry 320 339 9 8 8 9 1066610 1016450 23128 31806 27801 0 3 290906 31250 46875 = true := by
  decide +kernel

private theorem part_75 : entry 320 339 9 8 8 9 1066610 1016450 23128 27801 23387 0 3 257476 31250 46875 = true := by
  decide +kernel

private theorem part_76 : entry 320 339 9 8 8 9 1066610 1016450 23128 23387 18343 0 3 213539 31250 46875 = true := by
  decide +kernel

private theorem part_77 : entry 320 339 9 8 8 9 1066610 1016450 23128 18343 10427 0 3 143436 31250 46875 = true := by
  decide +kernel

private theorem chain_78 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 10427 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 10427) < 31250)

private theorem chain_74 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 31806 31250 46875 :=
  ChainAt.cons part_74 (ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (chain_78))))

private theorem part_79 : entry 320 339 9 8 8 9 1066610 1016450 23128 44453 39293 0 3 343909 46875 62500 = true := by
  decide +kernel

private theorem part_80 : entry 320 339 9 8 8 9 1066610 1016450 23128 39293 32989 0 3 306372 46875 62500 = true := by
  decide +kernel

private theorem part_81 : entry 320 339 9 8 8 9 1066610 1016450 23128 32989 25762 0 3 251215 46875 62500 = true := by
  decide +kernel

private theorem part_82 : entry 320 339 9 8 8 9 1066610 1016450 23128 25762 15133 0 3 157425 46875 62500 = true := by
  decide +kernel

private theorem chain_83 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 15133 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 15133) < 46875)

private theorem chain_69 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 44453 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (ChainAt.cons part_73 (chain_74))))) (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (chain_83)))))

private theorem chain_30 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 53410 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (chain_34)))) (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (chain_69))))

private theorem chain_29 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 55106 0 62500 :=
  ChainAt.cons part_29 (chain_30)

private theorem chain_19 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 146643 0 62500 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29))))))))))

private theorem part_84 : entry 320 339 9 8 8 9 1066610 1016450 23128 170926 156387 0 2 815908 62500 125000 = true := by
  decide +kernel

private theorem part_85 : entry 320 339 9 8 8 9 1066610 1016450 23128 156387 143577 0 2 776084 62500 125000 = true := by
  decide +kernel

private theorem part_86 : entry 320 339 9 8 8 9 1066610 1016450 23128 143577 131195 0 2 739046 62500 125000 = true := by
  decide +kernel

private theorem part_87 : entry 320 339 9 8 8 9 1066610 1016450 23128 131195 113772 0 2 701198 62500 125000 = true := by
  decide +kernel

private theorem part_88 : entry 320 339 9 8 8 9 1066610 1016450 23128 113772 95881 0 2 643757 62500 125000 = true := by
  decide +kernel

private theorem part_89 : entry 320 339 9 8 8 9 1066610 1016450 23128 95881 79255 0 2 578114 62500 125000 = true := by
  decide +kernel

private theorem part_90 : entry 320 339 9 8 8 9 1066610 1016450 23128 79255 65971 0 2 508470 62500 125000 = true := by
  decide +kernel

private theorem part_91 : entry 320 339 9 8 8 9 1066610 1016450 23128 65971 57269 0 2 443710 62500 125000 = true := by
  decide +kernel

private theorem part_92 : entry 320 339 9 8 8 9 1066610 1016450 23128 57269 51716 0 2 394441 62500 125000 = true := by
  decide +kernel

private theorem part_93 : entry 320 339 9 8 8 9 1066610 1016450 23128 51716 47306 0 2 358700 62500 125000 = true := by
  decide +kernel

private theorem part_94 : entry 320 339 9 8 8 9 1066610 1016450 23128 47306 43677 0 2 326852 62500 125000 = true := by
  decide +kernel

private theorem part_95 : entry 320 339 9 8 8 9 1066610 1016450 23128 43677 38175 0 3 297382 62500 125000 = true := by
  decide +kernel

private theorem part_96 : entry 320 339 9 8 8 9 1066610 1016450 23128 38175 28647 0 3 243616 62500 125000 = true := by
  decide +kernel

private theorem chain_97 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 28647 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28647) < 62500)

private theorem chain_96 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 38175 62500 125000 :=
  ChainAt.cons part_96 (chain_97)

private theorem chain_86 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 143577 62500 125000 :=
  ChainAt.cons part_86 (ChainAt.cons part_87 (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (chain_96))))))))))

private theorem chain_16 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 170926 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))) (ChainAt.cons part_84 (ChainAt.cons part_85 (chain_86)))

private theorem chain_9 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 207073 0 125000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))))))

private theorem part_98 : entry 320 339 9 8 8 9 1066610 1016450 23128 207073 188072 0 2 898995 125000 250000 = true := by
  decide +kernel

private theorem part_99 : entry 320 339 9 8 8 9 1066610 1016450 23128 188072 177300 0 2 847996 125000 250000 = true := by
  decide +kernel

private theorem part_100 : entry 320 339 9 8 8 9 1066610 1016450 23128 177300 168210 0 2 817410 125000 250000 = true := by
  decide +kernel

private theorem part_101 : entry 320 339 9 8 8 9 1066610 1016450 23128 168210 161438 0 2 790501 125000 250000 = true := by
  decide +kernel

private theorem part_102 : entry 320 339 9 8 8 9 1066610 1016450 23128 161438 155111 0 2 769721 125000 250000 = true := by
  decide +kernel

private theorem part_103 : entry 320 339 9 8 8 9 1066610 1016450 23128 155111 148801 0 2 749679 125000 250000 = true := by
  decide +kernel

private theorem part_104 : entry 320 339 9 8 8 9 1066610 1016450 23128 148801 137970 0 2 729025 125000 250000 = true := by
  decide +kernel

private theorem part_105 : entry 320 339 9 8 8 9 1066610 1016450 23128 137970 124947 0 2 691810 125000 250000 = true := by
  decide +kernel

private theorem part_106 : entry 320 339 9 8 8 9 1066610 1016450 23128 124947 109542 0 2 643517 125000 250000 = true := by
  decide +kernel

private theorem part_107 : entry 320 339 9 8 8 9 1066610 1016450 23128 109542 94215 0 2 579769 125000 250000 = true := by
  decide +kernel

private theorem part_108 : entry 320 339 9 8 8 9 1066610 1016450 23128 94215 77472 0 2 505806 125000 250000 = true := by
  decide +kernel

private theorem part_109 : entry 320 339 9 8 8 9 1066610 1016450 23128 77472 60719 0 2 403131 125000 250000 = true := by
  decide +kernel

private theorem part_110 : entry 320 339 9 8 8 9 1066610 1016450 23128 60719 41520 0 3 220535 125000 250000 = true := by
  decide +kernel

private theorem chain_111 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 41520 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 41520) < 125000)

private theorem chain_108 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 94215 125000 250000 :=
  ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (chain_111)))

private theorem chain_98 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 207073 125000 250000 :=
  ChainAt.cons part_98 (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.cons part_105 (ChainAt.cons part_106 (ChainAt.cons part_107 (chain_108))))))))))

private theorem chain_8 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 207073 0 250000 :=
  ChainAt.split (mid:=125000) (chain_9) (chain_98)

private theorem part_112 : entry 320 339 9 8 8 9 1066610 1016450 23128 244305 207486 0 2 987991 250000 500000 = true := by
  decide +kernel

private theorem part_113 : entry 320 339 9 8 8 9 1066610 1016450 23128 207486 191463 0 2 879788 250000 500000 = true := by
  decide +kernel

private theorem part_114 : entry 320 339 9 8 8 9 1066610 1016450 23128 191463 187266 0 2 826355 250000 500000 = true := by
  decide +kernel

private theorem part_115 : entry 320 339 9 8 8 9 1066610 1016450 23128 187266 184012 0 2 811514 250000 500000 = true := by
  decide +kernel

private theorem part_116 : entry 320 339 9 8 8 9 1066610 1016450 23128 184012 177164 0 2 799730 250000 500000 = true := by
  decide +kernel

private theorem part_117 : entry 320 339 9 8 8 9 1066610 1016450 23128 177164 167134 0 2 774061 250000 500000 = true := by
  decide +kernel

private theorem part_118 : entry 320 339 9 8 8 9 1066610 1016450 23128 167134 151961 0 2 733997 250000 500000 = true := by
  decide +kernel

private theorem part_119 : entry 320 339 9 8 8 9 1066610 1016450 23128 151961 131720 0 2 666062 250000 500000 = true := by
  decide +kernel

private theorem part_120 : entry 320 339 9 8 8 9 1066610 1016450 23128 131720 100666 0 2 552299 250000 500000 = true := by
  decide +kernel

private theorem chain_121 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 100666 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100666) < 250000)

private theorem chain_117 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 177164 250000 500000 :=
  ChainAt.cons part_117 (ChainAt.cons part_118 (ChainAt.cons part_119 (ChainAt.cons part_120 (chain_121))))

private theorem chain_3 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 244305 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (chain_8))))) (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (ChainAt.cons part_116 (chain_117))))))

private theorem part_122 : entry 320 339 9 8 8 9 1066610 1016450 23128 254000 214961 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_123 : entry 320 339 9 8 8 9 1066610 1016450 23128 214961 167426 0 2 834762 500000 1000000 = true := by
  decide +kernel

private theorem chain_124 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 167426 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167426) < 500000)

private theorem chain_0 : ChainAt 320 339 9 8 8 9 1066610 1016450 23128 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_122 (ChainAt.cons part_123 (chain_124)))

private theorem covered : Covers 320 339 9 8 8 9 1066610 1016450 23128 :=
  chain_0

private theorem checked : verify 320 8 9 9 1066610 1016450 23128 20 = true := by
  decide +kernel

theorem closeK8H9B9N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
