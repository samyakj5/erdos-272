module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 301 through 301, with avoiders of sizes 8 to 8 and 9 to 9. -/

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


private theorem part_1 : entry 301 301 9 8 8 9 1064844 992075 25982 254000 243302 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 301 301 9 8 8 9 1064844 992075 25982 243302 241519 0 2 989848 0 500000 = true := by
  decide +kernel

private theorem part_3 : entry 301 301 9 8 8 9 1064844 992075 25982 241519 239480 0 2 986226 0 500000 = true := by
  decide +kernel

private theorem part_5 : entry 301 301 9 8 8 9 1064844 992075 25982 239480 221255 0 2 982068 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 301 301 9 8 8 9 1064844 992075 25982 221255 210671 0 2 944090 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 301 301 9 8 8 9 1064844 992075 25982 210671 206728 0 2 921313 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 301 301 9 8 8 9 1064844 992075 25982 206728 204260 0 2 912682 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 301 301 9 8 8 9 1064844 992075 25982 204260 193208 0 2 907237 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 301 301 9 8 8 9 1064844 992075 25982 193208 186918 0 2 882443 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 301 301 9 8 8 9 1064844 992075 25982 186918 183327 0 2 868015 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 301 301 9 8 8 9 1064844 992075 25982 183327 178317 0 2 859669 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 301 301 9 8 8 9 1064844 992075 25982 178317 174301 0 2 847886 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 301 301 9 8 8 9 1064844 992075 25982 174301 170771 0 2 838322 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 301 301 9 8 8 9 1064844 992075 25982 170771 168953 0 2 829823 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 301 301 9 8 8 9 1064844 992075 25982 168953 166391 0 2 825412 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 301 301 9 8 8 9 1064844 992075 25982 166391 165191 0 2 819156 0 125000 = true := by
  decide +kernel

private theorem part_20 : entry 301 301 9 8 8 9 1064844 992075 25982 165191 151992 0 2 816208 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 301 301 9 8 8 9 1064844 992075 25982 151992 139707 0 2 783058 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 301 301 9 8 8 9 1064844 992075 25982 139707 129297 0 2 750882 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 301 301 9 8 8 9 1064844 992075 25982 129297 119876 0 2 722492 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 301 301 9 8 8 9 1064844 992075 25982 119876 107590 0 2 695797 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 301 301 9 8 8 9 1064844 992075 25982 107590 94668 0 2 659353 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 301 301 9 8 8 9 1064844 992075 25982 94668 83573 0 2 618698 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 301 301 9 8 8 9 1064844 992075 25982 83573 74861 0 2 581514 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 301 301 9 8 8 9 1064844 992075 25982 74861 69434 0 2 550549 0 62500 = true := by
  decide +kernel

private theorem part_29 : entry 301 301 9 8 8 9 1064844 992075 25982 69434 65970 0 2 530341 0 62500 = true := by
  decide +kernel

private theorem part_30 : entry 301 301 9 8 8 9 1064844 992075 25982 65970 64073 0 2 517027 0 62500 = true := by
  decide +kernel

private theorem part_32 : entry 301 301 9 8 8 9 1064844 992075 25982 64073 57416 0 2 509587 0 31250 = true := by
  decide +kernel

private theorem part_33 : entry 301 301 9 8 8 9 1064844 992075 25982 57416 53964 0 2 482567 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 301 301 9 8 8 9 1064844 992075 25982 53964 52010 0 2 467938 0 31250 = true := by
  decide +kernel

private theorem part_36 : entry 301 301 9 8 8 9 1064844 992075 25982 52010 46797 0 2 459449 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 301 301 9 8 8 9 1064844 992075 25982 46797 44207 0 2 435987 0 15625 = true := by
  decide +kernel

private theorem part_39 : entry 301 301 9 8 8 9 1064844 992075 25982 44207 40538 0 3 423844 0 7812 = true := by
  decide +kernel

private theorem part_40 : entry 301 301 9 8 8 9 1064844 992075 25982 40538 37050 0 3 406016 0 7812 = true := by
  decide +kernel

private theorem part_41 : entry 301 301 9 8 8 9 1064844 992075 25982 37050 33682 0 3 388302 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 301 301 9 8 8 9 1064844 992075 25982 33682 30640 0 3 370388 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 301 301 9 8 8 9 1064844 992075 25982 30640 27966 0 3 353420 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 301 301 9 8 8 9 1064844 992075 25982 27966 25022 2 3 337795 0 7812 = true := by
  decide +kernel

private theorem part_45 : entry 301 301 9 8 8 9 1064844 992075 25982 25022 21415 2 3 319701 0 7812 = true := by
  decide +kernel

private theorem part_46 : entry 301 301 9 8 8 9 1064844 992075 25982 21415 17496 2 3 296012 0 7812 = true := by
  decide +kernel

private theorem part_47 : entry 301 301 9 8 8 9 1064844 992075 25982 17496 13438 2 3 267879 0 7812 = true := by
  decide +kernel

private theorem part_48 : entry 301 301 9 8 8 9 1064844 992075 25982 13438 9334 2 3 235179 0 7812 = true := by
  decide +kernel

private theorem part_49 : entry 301 301 9 8 8 9 1064844 992075 25982 9334 5179 2 3 196560 0 7812 = true := by
  decide +kernel

private theorem part_50 : entry 301 301 9 8 8 9 1064844 992075 25982 5179 1007 2 3 147265 0 7812 = true := by
  decide +kernel

private theorem part_51 : entry 301 301 9 8 8 9 1064844 992075 25982 1007 0 3 3 66801 0 7812 = true := by
  decide +kernel

private theorem chain_49 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 9334 0 7812 :=
  ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.endAt part_51))

private theorem chain_39 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 44207 0 7812 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (chain_49))))))))))

private theorem part_52 : entry 301 301 9 8 8 9 1064844 992075 25982 44207 42913 0 2 412725 7812 15625 = true := by
  decide +kernel

private theorem part_54 : entry 301 301 9 8 8 9 1064844 992075 25982 42913 41408 0 3 406228 7812 11718 = true := by
  decide +kernel

private theorem part_55 : entry 301 301 9 8 8 9 1064844 992075 25982 41408 39747 0 3 398534 7812 11718 = true := by
  decide +kernel

private theorem part_56 : entry 301 301 9 8 8 9 1064844 992075 25982 39747 38293 0 3 389861 7812 11718 = true := by
  decide +kernel

private theorem part_57 : entry 301 301 9 8 8 9 1064844 992075 25982 38293 37041 0 3 382103 7812 11718 = true := by
  decide +kernel

private theorem part_58 : entry 301 301 9 8 8 9 1064844 992075 25982 37041 35579 0 3 375291 7812 11718 = true := by
  decide +kernel

private theorem part_59 : entry 301 301 9 8 8 9 1064844 992075 25982 35579 34386 0 3 367170 7812 11718 = true := by
  decide +kernel

private theorem part_60 : entry 301 301 9 8 8 9 1064844 992075 25982 34386 33071 0 3 360404 7812 11718 = true := by
  decide +kernel

private theorem part_61 : entry 301 301 9 8 8 9 1064844 992075 25982 33071 31940 0 3 352791 7812 11718 = true := by
  decide +kernel

private theorem part_62 : entry 301 301 9 8 8 9 1064844 992075 25982 31940 31049 0 3 346105 7812 11718 = true := by
  decide +kernel

private theorem part_63 : entry 301 301 9 8 8 9 1064844 992075 25982 31049 30042 0 3 340742 7812 11718 = true := by
  decide +kernel

private theorem part_64 : entry 301 301 9 8 8 9 1064844 992075 25982 30042 29267 0 3 334574 7812 11718 = true := by
  decide +kernel

private theorem part_65 : entry 301 301 9 8 8 9 1064844 992075 25982 29267 28590 0 3 329745 7812 11718 = true := by
  decide +kernel

private theorem part_66 : entry 301 301 9 8 8 9 1064844 992075 25982 28590 28012 0 3 325466 7812 11718 = true := by
  decide +kernel

private theorem part_67 : entry 301 301 9 8 8 9 1064844 992075 25982 28012 27112 2 3 321767 7812 11718 = true := by
  decide +kernel

private theorem part_68 : entry 301 301 9 8 8 9 1064844 992075 25982 27112 26099 2 3 315917 7812 11718 = true := by
  decide +kernel

private theorem part_69 : entry 301 301 9 8 8 9 1064844 992075 25982 26099 24941 2 3 309195 7812 11718 = true := by
  decide +kernel

private theorem part_70 : entry 301 301 9 8 8 9 1064844 992075 25982 24941 23421 2 3 301321 7812 11718 = true := by
  decide +kernel

private theorem part_71 : entry 301 301 9 8 8 9 1064844 992075 25982 23421 21708 2 3 290648 7812 11718 = true := by
  decide +kernel

private theorem part_72 : entry 301 301 9 8 8 9 1064844 992075 25982 21708 19571 2 3 278109 7812 11718 = true := by
  decide +kernel

private theorem part_73 : entry 301 301 9 8 8 9 1064844 992075 25982 19571 17200 2 3 261588 7812 11718 = true := by
  decide +kernel

private theorem part_74 : entry 301 301 9 8 8 9 1064844 992075 25982 17200 14502 2 3 241878 7812 11718 = true := by
  decide +kernel

private theorem part_75 : entry 301 301 9 8 8 9 1064844 992075 25982 14502 11518 2 3 217168 7812 11718 = true := by
  decide +kernel

private theorem part_76 : entry 301 301 9 8 8 9 1064844 992075 25982 11518 8148 2 3 185815 7812 11718 = true := by
  decide +kernel

private theorem part_77 : entry 301 301 9 8 8 9 1064844 992075 25982 8148 4252 2 3 141642 7812 11718 = true := by
  decide +kernel

private theorem part_78 : entry 301 301 9 8 8 9 1064844 992075 25982 4252 0 2 3 49160 7812 11718 = true := by
  decide +kernel

private theorem chain_72 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 21708 7812 11718 :=
  ChainAt.cons part_72 (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.endAt part_78))))))

private theorem chain_62 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 31940 7812 11718 :=
  ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (chain_72))))))))))

private theorem part_79 : entry 301 301 9 8 8 9 1064844 992075 25982 42913 41236 0 3 400219 11718 15625 = true := by
  decide +kernel

private theorem part_80 : entry 301 301 9 8 8 9 1064844 992075 25982 41236 39768 0 3 391410 11718 15625 = true := by
  decide +kernel

private theorem part_81 : entry 301 301 9 8 8 9 1064844 992075 25982 39768 38504 0 3 383527 11718 15625 = true := by
  decide +kernel

private theorem part_82 : entry 301 301 9 8 8 9 1064844 992075 25982 38504 37091 0 3 376601 11718 15625 = true := by
  decide +kernel

private theorem part_83 : entry 301 301 9 8 8 9 1064844 992075 25982 37091 35826 0 3 368698 11718 15625 = true := by
  decide +kernel

private theorem part_84 : entry 301 301 9 8 8 9 1064844 992075 25982 35826 34418 0 3 361470 11718 15625 = true := by
  decide +kernel

private theorem part_85 : entry 301 301 9 8 8 9 1064844 992075 25982 34418 33247 0 3 353244 11718 15625 = true := by
  decide +kernel

private theorem part_86 : entry 301 301 9 8 8 9 1064844 992075 25982 33247 32261 0 3 346246 11718 15625 = true := by
  decide +kernel

private theorem part_87 : entry 301 301 9 8 8 9 1064844 992075 25982 32261 31141 0 3 340238 11718 15625 = true := by
  decide +kernel

private theorem part_88 : entry 301 301 9 8 8 9 1064844 992075 25982 31141 30277 0 3 333275 11718 15625 = true := by
  decide +kernel

private theorem part_89 : entry 301 301 9 8 8 9 1064844 992075 25982 30277 29500 0 3 327797 11718 15625 = true := by
  decide +kernel

private theorem part_90 : entry 301 301 9 8 8 9 1064844 992075 25982 29500 28869 0 3 322788 11718 15625 = true := by
  decide +kernel

private theorem part_91 : entry 301 301 9 8 8 9 1064844 992075 25982 28869 28089 0 3 318660 11718 15625 = true := by
  decide +kernel

private theorem part_92 : entry 301 301 9 8 8 9 1064844 992075 25982 28089 27494 0 3 313477 11718 15625 = true := by
  decide +kernel

private theorem part_93 : entry 301 301 9 8 8 9 1064844 992075 25982 27494 26950 0 3 309463 11718 15625 = true := by
  decide +kernel

private theorem part_94 : entry 301 301 9 8 8 9 1064844 992075 25982 26950 26511 0 3 305744 11718 15625 = true := by
  decide +kernel

private theorem part_95 : entry 301 301 9 8 8 9 1064844 992075 25982 26511 26035 2 3 302707 11718 15625 = true := by
  decide +kernel

private theorem part_96 : entry 301 301 9 8 8 9 1064844 992075 25982 26035 25284 2 3 299379 11718 15625 = true := by
  decide +kernel

private theorem part_97 : entry 301 301 9 8 8 9 1064844 992075 25982 25284 24396 2 3 294046 11718 15625 = true := by
  decide +kernel

private theorem part_98 : entry 301 301 9 8 8 9 1064844 992075 25982 24396 23411 2 3 287606 11718 15625 = true := by
  decide +kernel

private theorem part_99 : entry 301 301 9 8 8 9 1064844 992075 25982 23411 22110 2 3 280279 11718 15625 = true := by
  decide +kernel

private theorem part_100 : entry 301 301 9 8 8 9 1064844 992075 25982 22110 20632 2 3 270280 11718 15625 = true := by
  decide +kernel

private theorem part_101 : entry 301 301 9 8 8 9 1064844 992075 25982 20632 18927 2 3 258423 11718 15625 = true := by
  decide +kernel

private theorem part_102 : entry 301 301 9 8 8 9 1064844 992075 25982 18927 17007 2 3 243983 11718 15625 = true := by
  decide +kernel

private theorem part_103 : entry 301 301 9 8 8 9 1064844 992075 25982 17007 14723 2 3 226546 11718 15625 = true := by
  decide +kernel

private theorem part_104 : entry 301 301 9 8 8 9 1064844 992075 25982 14723 12116 2 3 203714 11718 15625 = true := by
  decide +kernel

private theorem part_105 : entry 301 301 9 8 8 9 1064844 992075 25982 12116 9019 2 3 173688 11718 15625 = true := by
  decide +kernel

private theorem part_106 : entry 301 301 9 8 8 9 1064844 992075 25982 9019 5291 2 3 128089 11718 15625 = true := by
  decide +kernel

private theorem chain_107 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 5291 11718 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 5291) < 11718)

private theorem chain_97 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 25284 11718 15625 :=
  ChainAt.cons part_97 (ChainAt.cons part_98 (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.cons part_105 (ChainAt.cons part_106 (chain_107))))))))))

private theorem chain_87 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 32261 11718 15625 :=
  ChainAt.cons part_87 (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (chain_97))))))))))

private theorem chain_53 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 42913 7812 15625 :=
  ChainAt.split (mid:=11718) (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (chain_62))))))))) (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (chain_87)))))))))

private theorem chain_52 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 44207 7812 15625 :=
  ChainAt.cons part_52 (chain_53)

private theorem chain_38 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 44207 0 15625 :=
  ChainAt.split (mid:=7812) (chain_39) (chain_52)

private theorem part_108 : entry 301 301 9 8 8 9 1064844 992075 25982 52010 50373 0 2 439714 15625 31250 = true := by
  decide +kernel

private theorem part_110 : entry 301 301 9 8 8 9 1064844 992075 25982 50373 48545 0 2 431859 15625 23437 = true := by
  decide +kernel

private theorem part_112 : entry 301 301 9 8 8 9 1064844 992075 25982 48545 46768 0 2 422908 15625 19531 = true := by
  decide +kernel

private theorem part_113 : entry 301 301 9 8 8 9 1064844 992075 25982 46768 45319 0 3 414012 15625 19531 = true := by
  decide +kernel

private theorem part_114 : entry 301 301 9 8 8 9 1064844 992075 25982 45319 43998 0 3 406606 15625 19531 = true := by
  decide +kernel

private theorem part_115 : entry 301 301 9 8 8 9 1064844 992075 25982 43998 42453 0 3 399730 15625 19531 = true := by
  decide +kernel

private theorem part_116 : entry 301 301 9 8 8 9 1064844 992075 25982 42453 41008 0 3 391526 15625 19531 = true := by
  decide +kernel

private theorem part_117 : entry 301 301 9 8 8 9 1064844 992075 25982 41008 39703 0 3 383687 15625 19531 = true := by
  decide +kernel

private theorem part_118 : entry 301 301 9 8 8 9 1064844 992075 25982 39703 38252 0 3 376459 15625 19531 = true := by
  decide +kernel

private theorem part_119 : entry 301 301 9 8 8 9 1064844 992075 25982 38252 36984 0 3 368248 15625 19531 = true := by
  decide +kernel

private theorem part_120 : entry 301 301 9 8 8 9 1064844 992075 25982 36984 35575 0 3 360910 15625 19531 = true := by
  decide +kernel

private theorem part_121 : entry 301 301 9 8 8 9 1064844 992075 25982 35575 34314 0 3 352567 15625 19531 = true := by
  decide +kernel

private theorem part_122 : entry 301 301 9 8 8 9 1064844 992075 25982 34314 33273 0 3 344920 15625 19531 = true := by
  decide +kernel

private theorem part_123 : entry 301 301 9 8 8 9 1064844 992075 25982 33273 32092 0 3 338469 15625 19531 = true := by
  decide +kernel

private theorem part_124 : entry 301 301 9 8 8 9 1064844 992075 25982 32092 31156 0 3 330989 15625 19531 = true := by
  decide +kernel

private theorem part_125 : entry 301 301 9 8 8 9 1064844 992075 25982 31156 30322 0 3 324930 15625 19531 = true := by
  decide +kernel

private theorem part_126 : entry 301 301 9 8 8 9 1064844 992075 25982 30322 29371 0 3 319429 15625 19531 = true := by
  decide +kernel

private theorem part_127 : entry 301 301 9 8 8 9 1064844 992075 25982 29371 28608 0 3 313031 15625 19531 = true := by
  decide +kernel

private theorem part_128 : entry 301 301 9 8 8 9 1064844 992075 25982 28608 27939 0 3 307795 15625 19531 = true := by
  decide +kernel

private theorem part_129 : entry 301 301 9 8 8 9 1064844 992075 25982 27939 27382 0 3 303125 15625 19531 = true := by
  decide +kernel

private theorem part_130 : entry 301 301 9 8 8 9 1064844 992075 25982 27382 26648 0 3 299178 15625 19531 = true := by
  decide +kernel

private theorem part_131 : entry 301 301 9 8 8 9 1064844 992075 25982 26648 26089 0 3 293889 15625 19531 = true := by
  decide +kernel

private theorem part_132 : entry 301 301 9 8 8 9 1064844 992075 25982 26089 25594 0 3 289792 15625 19531 = true := by
  decide +kernel

private theorem part_133 : entry 301 301 9 8 8 9 1064844 992075 25982 25594 25222 0 3 286111 15625 19531 = true := by
  decide +kernel

private theorem part_134 : entry 301 301 9 8 8 9 1064844 992075 25982 25222 24896 0 3 283312 15625 19531 = true := by
  decide +kernel

private theorem part_135 : entry 301 301 9 8 8 9 1064844 992075 25982 24896 24460 2 3 280834 15625 19531 = true := by
  decide +kernel

private theorem part_136 : entry 301 301 9 8 8 9 1064844 992075 25982 24460 23882 2 3 277482 15625 19531 = true := by
  decide +kernel

private theorem part_137 : entry 301 301 9 8 8 9 1064844 992075 25982 23882 23221 2 3 272972 15625 19531 = true := by
  decide +kernel

private theorem part_138 : entry 301 301 9 8 8 9 1064844 992075 25982 23221 22521 2 3 267713 15625 19531 = true := by
  decide +kernel

private theorem part_139 : entry 301 301 9 8 8 9 1064844 992075 25982 22521 21511 2 3 262019 15625 19531 = true := by
  decide +kernel

private theorem part_140 : entry 301 301 9 8 8 9 1064844 992075 25982 21511 20373 2 3 253562 15625 19531 = true := by
  decide +kernel

private theorem part_141 : entry 301 301 9 8 8 9 1064844 992075 25982 20373 19098 2 3 243651 15625 19531 = true := by
  decide +kernel

private theorem part_142 : entry 301 301 9 8 8 9 1064844 992075 25982 19098 17545 2 3 232000 15625 19531 = true := by
  decide +kernel

private theorem part_143 : entry 301 301 9 8 8 9 1064844 992075 25982 17545 15662 2 3 216884 15625 19531 = true := by
  decide +kernel

private theorem part_144 : entry 301 301 9 8 8 9 1064844 992075 25982 15662 13453 2 3 196842 15625 19531 = true := by
  decide +kernel

private theorem part_145 : entry 301 301 9 8 8 9 1064844 992075 25982 13453 10755 2 3 169977 15625 19531 = true := by
  decide +kernel

private theorem part_146 : entry 301 301 9 8 8 9 1064844 992075 25982 10755 7360 2 3 128569 15625 19531 = true := by
  decide +kernel

private theorem chain_147 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 7360 15625 19531 :=
  ChainAt.close (by decide +kernel : min 19531 (Maple.exteriorCost 7360) < 15625)

private theorem chain_141 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 20373 15625 19531 :=
  ChainAt.cons part_141 (ChainAt.cons part_142 (ChainAt.cons part_143 (ChainAt.cons part_144 (ChainAt.cons part_145 (ChainAt.cons part_146 (chain_147))))))

private theorem chain_131 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 26648 15625 19531 :=
  ChainAt.cons part_131 (ChainAt.cons part_132 (ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (ChainAt.cons part_137 (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (chain_141))))))))))

private theorem chain_121 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 35575 15625 19531 :=
  ChainAt.cons part_121 (ChainAt.cons part_122 (ChainAt.cons part_123 (ChainAt.cons part_124 (ChainAt.cons part_125 (ChainAt.cons part_126 (ChainAt.cons part_127 (ChainAt.cons part_128 (ChainAt.cons part_129 (ChainAt.cons part_130 (chain_131))))))))))

private theorem part_148 : entry 301 301 9 8 8 9 1064844 992075 25982 48545 46132 0 3 417200 19531 23437 = true := by
  decide +kernel

private theorem part_149 : entry 301 301 9 8 8 9 1064844 992075 25982 46132 43995 0 3 404765 19531 23437 = true := by
  decide +kernel

private theorem part_150 : entry 301 301 9 8 8 9 1064844 992075 25982 43995 41743 0 3 393405 19531 23437 = true := by
  decide +kernel

private theorem part_151 : entry 301 301 9 8 8 9 1064844 992075 25982 41743 39320 0 3 381043 19531 23437 = true := by
  decide +kernel

private theorem part_152 : entry 301 301 9 8 8 9 1064844 992075 25982 39320 37131 0 3 367248 19531 23437 = true := by
  decide +kernel

private theorem part_153 : entry 301 301 9 8 8 9 1064844 992075 25982 37131 34874 0 3 354292 19531 23437 = true := by
  decide +kernel

private theorem part_154 : entry 301 301 9 8 8 9 1064844 992075 25982 34874 32650 0 3 340380 19531 23437 = true := by
  decide +kernel

private theorem part_155 : entry 301 301 9 8 8 9 1064844 992075 25982 32650 30734 0 3 326048 19531 23437 = true := by
  decide +kernel

private theorem part_156 : entry 301 301 9 8 8 9 1064844 992075 25982 30734 28890 0 3 313133 19531 23437 = true := by
  decide +kernel

private theorem part_157 : entry 301 301 9 8 8 9 1064844 992075 25982 28890 27045 0 3 300137 19531 23437 = true := by
  decide +kernel

private theorem part_158 : entry 301 301 9 8 8 9 1064844 992075 25982 27045 25471 0 3 286493 19531 23437 = true := by
  decide +kernel

private theorem part_159 : entry 301 301 9 8 8 9 1064844 992075 25982 25471 24005 0 3 274268 19531 23437 = true := by
  decide +kernel

private theorem part_160 : entry 301 301 9 8 8 9 1064844 992075 25982 24005 22612 0 3 262322 19531 23437 = true := by
  decide +kernel

private theorem part_161 : entry 301 301 9 8 8 9 1064844 992075 25982 22612 21153 2 3 250390 19531 23437 = true := by
  decide +kernel

private theorem part_162 : entry 301 301 9 8 8 9 1064844 992075 25982 21153 19306 2 3 237182 19531 23437 = true := by
  decide +kernel

private theorem part_163 : entry 301 301 9 8 8 9 1064844 992075 25982 19306 17064 2 3 219190 19531 23437 = true := by
  decide +kernel

private theorem part_164 : entry 301 301 9 8 8 9 1064844 992075 25982 17064 14262 2 3 194841 19531 23437 = true := by
  decide +kernel

private theorem part_165 : entry 301 301 9 8 8 9 1064844 992075 25982 14262 10679 2 3 158392 19531 23437 = true := by
  decide +kernel

private theorem part_166 : entry 301 301 9 8 8 9 1064844 992075 25982 10679 5126 2 3 86391 19531 23437 = true := by
  decide +kernel

private theorem chain_167 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 5126 19531 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 5126) < 19531)

private theorem chain_157 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 28890 19531 23437 :=
  ChainAt.cons part_157 (ChainAt.cons part_158 (ChainAt.cons part_159 (ChainAt.cons part_160 (ChainAt.cons part_161 (ChainAt.cons part_162 (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (chain_167))))))))))

private theorem chain_111 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 48545 15625 23437 :=
  ChainAt.split (mid:=19531) (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (ChainAt.cons part_119 (ChainAt.cons part_120 (chain_121)))))))))) (ChainAt.cons part_148 (ChainAt.cons part_149 (ChainAt.cons part_150 (ChainAt.cons part_151 (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (chain_157))))))))))

private theorem part_168 : entry 301 301 9 8 8 9 1064844 992075 25982 50373 48105 0 2 420684 23437 31250 = true := by
  decide +kernel

private theorem part_170 : entry 301 301 9 8 8 9 1064844 992075 25982 48105 44885 0 3 408996 23437 27343 = true := by
  decide +kernel

private theorem part_171 : entry 301 301 9 8 8 9 1064844 992075 25982 44885 41538 0 3 391758 23437 27343 = true := by
  decide +kernel

private theorem part_172 : entry 301 301 9 8 8 9 1064844 992075 25982 41538 38163 0 3 372932 23437 27343 = true := by
  decide +kernel

private theorem part_173 : entry 301 301 9 8 8 9 1064844 992075 25982 38163 34771 0 3 352850 23437 27343 = true := by
  decide +kernel

private theorem part_174 : entry 301 301 9 8 8 9 1064844 992075 25982 34771 31537 0 3 331336 23437 27343 = true := by
  decide +kernel

private theorem part_175 : entry 301 301 9 8 8 9 1064844 992075 25982 31537 28448 0 3 309302 23437 27343 = true := by
  decide +kernel

private theorem part_176 : entry 301 301 9 8 8 9 1064844 992075 25982 28448 25516 0 3 286516 23437 27343 = true := by
  decide +kernel

private theorem part_177 : entry 301 301 9 8 8 9 1064844 992075 25982 25516 22892 0 3 262863 23437 27343 = true := by
  decide +kernel

private theorem part_178 : entry 301 301 9 8 8 9 1064844 992075 25982 22892 20283 0 3 239476 23437 27343 = true := by
  decide +kernel

private theorem part_179 : entry 301 301 9 8 8 9 1064844 992075 25982 20283 17459 2 3 213339 23437 27343 = true := by
  decide +kernel

private theorem part_180 : entry 301 301 9 8 8 9 1064844 992075 25982 17459 13619 2 3 180105 23437 27343 = true := by
  decide +kernel

private theorem part_181 : entry 301 301 9 8 8 9 1064844 992075 25982 13619 8318 2 3 117056 23437 27343 = true := by
  decide +kernel

private theorem chain_182 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 8318 23437 27343 :=
  ChainAt.close (by decide +kernel : min 27343 (Maple.exteriorCost 8318) < 23437)

private theorem chain_179 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 20283 23437 27343 :=
  ChainAt.cons part_179 (ChainAt.cons part_180 (ChainAt.cons part_181 (chain_182)))

private theorem part_183 : entry 301 301 9 8 8 9 1064844 992075 25982 48105 46655 0 3 402809 27343 31250 = true := by
  decide +kernel

private theorem part_184 : entry 301 301 9 8 8 9 1064844 992075 25982 46655 44923 0 3 394932 27343 31250 = true := by
  decide +kernel

private theorem part_185 : entry 301 301 9 8 8 9 1064844 992075 25982 44923 43287 0 3 385295 27343 31250 = true := by
  decide +kernel

private theorem part_186 : entry 301 301 9 8 8 9 1064844 992075 25982 43287 41326 0 3 375945 27343 31250 = true := by
  decide +kernel

private theorem part_187 : entry 301 301 9 8 8 9 1064844 992075 25982 41326 39446 0 3 364392 27343 31250 = true := by
  decide +kernel

private theorem part_188 : entry 301 301 9 8 8 9 1064844 992075 25982 39446 37362 0 3 352928 27343 31250 = true := by
  decide +kernel

private theorem part_189 : entry 301 301 9 8 8 9 1064844 992075 25982 37362 35090 0 3 339724 27343 31250 = true := by
  decide +kernel

private theorem part_190 : entry 301 301 9 8 8 9 1064844 992075 25982 35090 32919 0 3 324653 27343 31250 = true := by
  decide +kernel

private theorem part_191 : entry 301 301 9 8 8 9 1064844 992075 25982 32919 30704 0 3 309492 27343 31250 = true := by
  decide +kernel

private theorem part_192 : entry 301 301 9 8 8 9 1064844 992075 25982 30704 28460 0 3 293123 27343 31250 = true := by
  decide +kernel

private theorem part_193 : entry 301 301 9 8 8 9 1064844 992075 25982 28460 26233 0 3 275426 27343 31250 = true := by
  decide +kernel

private theorem part_194 : entry 301 301 9 8 8 9 1064844 992075 25982 26233 23946 0 3 256495 27343 31250 = true := by
  decide +kernel

private theorem part_195 : entry 301 301 9 8 8 9 1064844 992075 25982 23946 21610 0 3 235240 27343 31250 = true := by
  decide +kernel

private theorem part_196 : entry 301 301 9 8 8 9 1064844 992075 25982 21610 19199 0 3 210960 27343 31250 = true := by
  decide +kernel

private theorem part_197 : entry 301 301 9 8 8 9 1064844 992075 25982 19199 16307 2 3 181865 27343 31250 = true := by
  decide +kernel

private theorem part_198 : entry 301 301 9 8 8 9 1064844 992075 25982 16307 11958 2 3 136930 27343 31250 = true := by
  decide +kernel

private theorem chain_199 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 11958 27343 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 11958) < 27343)

private theorem chain_192 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 30704 27343 31250 :=
  ChainAt.cons part_192 (ChainAt.cons part_193 (ChainAt.cons part_194 (ChainAt.cons part_195 (ChainAt.cons part_196 (ChainAt.cons part_197 (ChainAt.cons part_198 (chain_199)))))))

private theorem chain_169 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 48105 23437 31250 :=
  ChainAt.split (mid:=27343) (ChainAt.cons part_170 (ChainAt.cons part_171 (ChainAt.cons part_172 (ChainAt.cons part_173 (ChainAt.cons part_174 (ChainAt.cons part_175 (ChainAt.cons part_176 (ChainAt.cons part_177 (ChainAt.cons part_178 (chain_179)))))))))) (ChainAt.cons part_183 (ChainAt.cons part_184 (ChainAt.cons part_185 (ChainAt.cons part_186 (ChainAt.cons part_187 (ChainAt.cons part_188 (ChainAt.cons part_189 (ChainAt.cons part_190 (ChainAt.cons part_191 (chain_192))))))))))

private theorem chain_109 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 50373 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_110 (chain_111)) (ChainAt.cons part_168 (chain_169))

private theorem chain_35 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 52010 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_36 (ChainAt.cons part_37 (chain_38))) (ChainAt.cons part_108 (chain_109))

private theorem part_200 : entry 301 301 9 8 8 9 1064844 992075 25982 64073 59349 0 2 475910 31250 62500 = true := by
  decide +kernel

private theorem part_201 : entry 301 301 9 8 8 9 1064844 992075 25982 59349 56685 0 2 453956 31250 62500 = true := by
  decide +kernel

private theorem part_202 : entry 301 301 9 8 8 9 1064844 992075 25982 56685 55192 0 2 441053 31250 62500 = true := by
  decide +kernel

private theorem part_204 : entry 301 301 9 8 8 9 1064844 992075 25982 55192 52013 0 2 433639 31250 46875 = true := by
  decide +kernel

private theorem part_205 : entry 301 301 9 8 8 9 1064844 992075 25982 52013 50513 0 2 417375 31250 46875 = true := by
  decide +kernel

private theorem part_207 : entry 301 301 9 8 8 9 1064844 992075 25982 50513 48701 0 2 409456 31250 39062 = true := by
  decide +kernel

private theorem part_208 : entry 301 301 9 8 8 9 1064844 992075 25982 48701 47417 0 3 399661 31250 39062 = true := by
  decide +kernel

private theorem part_210 : entry 301 301 9 8 8 9 1064844 992075 25982 47417 45644 0 3 392557 31250 35156 = true := by
  decide +kernel

private theorem part_211 : entry 301 301 9 8 8 9 1064844 992075 25982 45644 43924 0 3 382511 31250 35156 = true := by
  decide +kernel

private theorem part_212 : entry 301 301 9 8 8 9 1064844 992075 25982 43924 41987 0 3 372479 31250 35156 = true := by
  decide +kernel

private theorem part_213 : entry 301 301 9 8 8 9 1064844 992075 25982 41987 39692 0 3 360812 31250 35156 = true := by
  decide +kernel

private theorem part_214 : entry 301 301 9 8 8 9 1064844 992075 25982 39692 37461 0 3 346425 31250 35156 = true := by
  decide +kernel

private theorem part_215 : entry 301 301 9 8 8 9 1064844 992075 25982 37461 35049 0 3 331772 31250 35156 = true := by
  decide +kernel

private theorem part_216 : entry 301 301 9 8 8 9 1064844 992075 25982 35049 32477 0 3 315071 31250 35156 = true := by
  decide +kernel

private theorem part_217 : entry 301 301 9 8 8 9 1064844 992075 25982 32477 29914 0 3 296089 31250 35156 = true := by
  decide +kernel

private theorem part_218 : entry 301 301 9 8 8 9 1064844 992075 25982 29914 27288 0 3 275691 31250 35156 = true := by
  decide +kernel

private theorem part_219 : entry 301 301 9 8 8 9 1064844 992075 25982 27288 24582 0 3 252824 31250 35156 = true := by
  decide +kernel

private theorem part_220 : entry 301 301 9 8 8 9 1064844 992075 25982 24582 21819 0 3 226430 31250 35156 = true := by
  decide +kernel

private theorem part_221 : entry 301 301 9 8 8 9 1064844 992075 25982 21819 18642 0 3 195061 31250 35156 = true := by
  decide +kernel

private theorem part_222 : entry 301 301 9 8 8 9 1064844 992075 25982 18642 14793 0 3 148797 31250 35156 = true := by
  decide +kernel

private theorem chain_223 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 14793 31250 35156 :=
  ChainAt.close (by decide +kernel : min 35156 (Maple.exteriorCost 14793) < 31250)

private theorem chain_217 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 32477 31250 35156 :=
  ChainAt.cons part_217 (ChainAt.cons part_218 (ChainAt.cons part_219 (ChainAt.cons part_220 (ChainAt.cons part_221 (ChainAt.cons part_222 (chain_223))))))

private theorem part_224 : entry 301 301 9 8 8 9 1064844 992075 25982 47417 44473 0 3 385754 35156 39062 = true := by
  decide +kernel

private theorem part_225 : entry 301 301 9 8 8 9 1064844 992075 25982 44473 41354 0 3 368363 35156 39062 = true := by
  decide +kernel

private theorem part_226 : entry 301 301 9 8 8 9 1064844 992075 25982 41354 37907 0 3 348877 35156 39062 = true := by
  decide +kernel

private theorem part_227 : entry 301 301 9 8 8 9 1064844 992075 25982 37907 34220 0 3 325809 35156 39062 = true := by
  decide +kernel

private theorem part_228 : entry 301 301 9 8 8 9 1064844 992075 25982 34220 30239 0 3 298882 35156 39062 = true := by
  decide +kernel

private theorem part_229 : entry 301 301 9 8 8 9 1064844 992075 25982 30239 26115 0 3 266262 35156 39062 = true := by
  decide +kernel

private theorem part_230 : entry 301 301 9 8 8 9 1064844 992075 25982 26115 21764 0 3 226597 35156 39062 = true := by
  decide +kernel

private theorem part_231 : entry 301 301 9 8 8 9 1064844 992075 25982 21764 16779 0 3 172580 35156 39062 = true := by
  decide +kernel

private theorem chain_232 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 16779 35156 39062 :=
  ChainAt.close (by decide +kernel : min 39062 (Maple.exteriorCost 16779) < 35156)

private theorem chain_231 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 21764 35156 39062 :=
  ChainAt.cons part_231 (chain_232)

private theorem chain_209 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 47417 31250 39062 :=
  ChainAt.split (mid:=35156) (ChainAt.cons part_210 (ChainAt.cons part_211 (ChainAt.cons part_212 (ChainAt.cons part_213 (ChainAt.cons part_214 (ChainAt.cons part_215 (ChainAt.cons part_216 (chain_217)))))))) (ChainAt.cons part_224 (ChainAt.cons part_225 (ChainAt.cons part_226 (ChainAt.cons part_227 (ChainAt.cons part_228 (ChainAt.cons part_229 (ChainAt.cons part_230 (chain_231))))))))

private theorem chain_207 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 50513 31250 39062 :=
  ChainAt.cons part_207 (ChainAt.cons part_208 (chain_209))

private theorem part_233 : entry 301 301 9 8 8 9 1064844 992075 25982 50513 49253 0 3 396591 39062 46875 = true := by
  decide +kernel

private theorem part_234 : entry 301 301 9 8 8 9 1064844 992075 25982 49253 48005 0 3 389403 39062 46875 = true := by
  decide +kernel

private theorem part_235 : entry 301 301 9 8 8 9 1064844 992075 25982 48005 46767 0 3 382134 39062 46875 = true := by
  decide +kernel

private theorem part_236 : entry 301 301 9 8 8 9 1064844 992075 25982 46767 45172 0 3 374767 39062 46875 = true := by
  decide +kernel

private theorem part_237 : entry 301 301 9 8 8 9 1064844 992075 25982 45172 43527 0 3 365026 39062 46875 = true := by
  decide +kernel

private theorem part_238 : entry 301 301 9 8 8 9 1064844 992075 25982 43527 41483 0 3 354662 39062 46875 = true := by
  decide +kernel

private theorem part_239 : entry 301 301 9 8 8 9 1064844 992075 25982 41483 39118 0 3 341284 39062 46875 = true := by
  decide +kernel

private theorem part_240 : entry 301 301 9 8 8 9 1064844 992075 25982 39118 36703 0 3 325016 39062 46875 = true := by
  decide +kernel

private theorem part_241 : entry 301 301 9 8 8 9 1064844 992075 25982 36703 33948 0 3 307375 39062 46875 = true := by
  decide +kernel

private theorem part_242 : entry 301 301 9 8 8 9 1064844 992075 25982 33948 30983 0 3 285694 39062 46875 = true := by
  decide +kernel

private theorem part_243 : entry 301 301 9 8 8 9 1064844 992075 25982 30983 27595 0 3 259960 39062 46875 = true := by
  decide +kernel

private theorem part_244 : entry 301 301 9 8 8 9 1064844 992075 25982 27595 23861 0 3 226195 39062 46875 = true := by
  decide +kernel

private theorem part_245 : entry 301 301 9 8 8 9 1064844 992075 25982 23861 19481 0 3 179677 39062 46875 = true := by
  decide +kernel

private theorem part_246 : entry 301 301 9 8 8 9 1064844 992075 25982 19481 12880 0 3 78809 39062 46875 = true := by
  decide +kernel

private theorem chain_247 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 12880 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 12880) < 39062)

private theorem chain_243 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 30983 39062 46875 :=
  ChainAt.cons part_243 (ChainAt.cons part_244 (ChainAt.cons part_245 (ChainAt.cons part_246 (chain_247))))

private theorem chain_233 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 50513 39062 46875 :=
  ChainAt.cons part_233 (ChainAt.cons part_234 (ChainAt.cons part_235 (ChainAt.cons part_236 (ChainAt.cons part_237 (ChainAt.cons part_238 (ChainAt.cons part_239 (ChainAt.cons part_240 (ChainAt.cons part_241 (ChainAt.cons part_242 (chain_243))))))))))

private theorem chain_206 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 50513 31250 46875 :=
  ChainAt.split (mid:=39062) (chain_207) (chain_233)

private theorem part_248 : entry 301 301 9 8 8 9 1064844 992075 25982 55192 51780 0 2 409675 46875 62500 = true := by
  decide +kernel

private theorem part_249 : entry 301 301 9 8 8 9 1064844 992075 25982 51780 50051 0 2 390161 46875 62500 = true := by
  decide +kernel

private theorem part_250 : entry 301 301 9 8 8 9 1064844 992075 25982 50051 48835 0 3 379832 46875 62500 = true := by
  decide +kernel

private theorem part_251 : entry 301 301 9 8 8 9 1064844 992075 25982 48835 47627 0 3 372370 46875 62500 = true := by
  decide +kernel

private theorem part_252 : entry 301 301 9 8 8 9 1064844 992075 25982 47627 46391 0 3 364781 46875 62500 = true := by
  decide +kernel

private theorem part_253 : entry 301 301 9 8 8 9 1064844 992075 25982 46391 44330 0 3 356822 46875 62500 = true := by
  decide +kernel

private theorem part_254 : entry 301 301 9 8 8 9 1064844 992075 25982 44330 42360 0 3 343070 46875 62500 = true := by
  decide +kernel

private theorem part_255 : entry 301 301 9 8 8 9 1064844 992075 25982 42360 40031 0 3 329292 46875 62500 = true := by
  decide +kernel

private theorem part_256 : entry 301 301 9 8 8 9 1064844 992075 25982 40031 37437 0 3 312071 46875 62500 = true := by
  decide +kernel

private theorem part_257 : entry 301 301 9 8 8 9 1064844 992075 25982 37437 34550 0 3 291446 46875 62500 = true := by
  decide +kernel

private theorem part_258 : entry 301 301 9 8 8 9 1064844 992075 25982 34550 31446 0 3 266189 46875 62500 = true := by
  decide +kernel

private theorem part_259 : entry 301 301 9 8 8 9 1064844 992075 25982 31446 28123 0 3 235226 46875 62500 = true := by
  decide +kernel

private theorem part_260 : entry 301 301 9 8 8 9 1064844 992075 25982 28123 23817 0 3 194914 46875 62500 = true := by
  decide +kernel

private theorem part_261 : entry 301 301 9 8 8 9 1064844 992075 25982 23817 16587 0 3 111162 46875 62500 = true := by
  decide +kernel

private theorem chain_262 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 16587 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 16587) < 46875)

private theorem chain_261 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 23817 46875 62500 :=
  ChainAt.cons part_261 (chain_262)

private theorem chain_251 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 48835 46875 62500 :=
  ChainAt.cons part_251 (ChainAt.cons part_252 (ChainAt.cons part_253 (ChainAt.cons part_254 (ChainAt.cons part_255 (ChainAt.cons part_256 (ChainAt.cons part_257 (ChainAt.cons part_258 (ChainAt.cons part_259 (ChainAt.cons part_260 (chain_261))))))))))

private theorem chain_203 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 55192 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_204 (ChainAt.cons part_205 (chain_206))) (ChainAt.cons part_248 (ChainAt.cons part_249 (ChainAt.cons part_250 (chain_251))))

private theorem chain_31 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 64073 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35)))) (ChainAt.cons part_200 (ChainAt.cons part_201 (ChainAt.cons part_202 (chain_203))))

private theorem chain_29 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 69434 0 62500 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (chain_31))

private theorem part_263 : entry 301 301 9 8 8 9 1064844 992075 25982 165191 149966 0 2 800457 62500 125000 = true := by
  decide +kernel

private theorem part_264 : entry 301 301 9 8 8 9 1064844 992075 25982 149966 136322 0 2 757767 62500 125000 = true := by
  decide +kernel

private theorem part_265 : entry 301 301 9 8 8 9 1064844 992075 25982 136322 119770 0 2 717136 62500 125000 = true := by
  decide +kernel

private theorem part_266 : entry 301 301 9 8 8 9 1064844 992075 25982 119770 103210 0 2 664154 62500 125000 = true := by
  decide +kernel

private theorem part_267 : entry 301 301 9 8 8 9 1064844 992075 25982 103210 88173 0 2 605970 62500 125000 = true := by
  decide +kernel

private theorem part_268 : entry 301 301 9 8 8 9 1064844 992075 25982 88173 76032 0 2 547081 62500 125000 = true := by
  decide +kernel

private theorem part_269 : entry 301 301 9 8 8 9 1064844 992075 25982 76032 67789 0 2 493660 62500 125000 = true := by
  decide +kernel

private theorem part_270 : entry 301 301 9 8 8 9 1064844 992075 25982 67789 62881 0 2 453213 62500 125000 = true := by
  decide +kernel

private theorem part_271 : entry 301 301 9 8 8 9 1064844 992075 25982 62881 59990 0 2 426986 62500 125000 = true := by
  decide +kernel

private theorem part_272 : entry 301 301 9 8 8 9 1064844 992075 25982 59990 58466 0 2 410604 62500 125000 = true := by
  decide +kernel

private theorem part_274 : entry 301 301 9 8 8 9 1064844 992075 25982 58466 54966 0 2 401647 62500 93604 = true := by
  decide +kernel

private theorem part_275 : entry 301 301 9 8 8 9 1064844 992075 25982 54966 53087 0 2 380112 62500 93604 = true := by
  decide +kernel

private theorem part_277 : entry 301 301 9 8 8 9 1064844 992075 25982 53087 49281 0 3 367918 62500 78052 = true := by
  decide +kernel

private theorem part_278 : entry 301 301 9 8 8 9 1064844 992075 25982 49281 44610 0 3 341570 62500 78052 = true := by
  decide +kernel

private theorem part_279 : entry 301 301 9 8 8 9 1064844 992075 25982 44610 39074 0 3 305305 62500 78052 = true := by
  decide +kernel

private theorem part_280 : entry 301 301 9 8 8 9 1064844 992075 25982 39074 32686 0 3 253457 62500 78052 = true := by
  decide +kernel

private theorem part_281 : entry 301 301 9 8 8 9 1064844 992075 25982 32686 23120 0 3 164070 62500 78052 = true := by
  decide +kernel

private theorem chain_282 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 23120 62500 78052 :=
  ChainAt.close (by decide +kernel : min 78052 (Maple.exteriorCost 23120) < 62500)

private theorem part_283 : entry 301 301 9 8 8 9 1064844 992075 25982 53087 48028 0 3 331059 78052 93604 = true := by
  decide +kernel

private theorem part_284 : entry 301 301 9 8 8 9 1064844 992075 25982 48028 41656 0 3 286570 78052 93604 = true := by
  decide +kernel

private theorem part_285 : entry 301 301 9 8 8 9 1064844 992075 25982 41656 32331 0 3 210274 78052 93604 = true := by
  decide +kernel

private theorem chain_286 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 32331 78052 93604 :=
  ChainAt.close (by decide +kernel : min 93604 (Maple.exteriorCost 32331) < 78052)

private theorem chain_276 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 53087 62500 93604 :=
  ChainAt.split (mid:=78052) (ChainAt.cons part_277 (ChainAt.cons part_278 (ChainAt.cons part_279 (ChainAt.cons part_280 (ChainAt.cons part_281 (chain_282)))))) (ChainAt.cons part_283 (ChainAt.cons part_284 (ChainAt.cons part_285 (chain_286))))

private theorem part_287 : entry 301 301 9 8 8 9 1064844 992075 25982 58466 54418 0 2 332348 93604 125000 = true := by
  decide +kernel

private theorem part_288 : entry 301 301 9 8 8 9 1064844 992075 25982 54418 48156 0 3 294993 93604 125000 = true := by
  decide +kernel

private theorem part_289 : entry 301 301 9 8 8 9 1064844 992075 25982 48156 37428 0 3 216009 93604 125000 = true := by
  decide +kernel

private theorem chain_290 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 37428 93604 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 37428) < 93604)

private theorem chain_273 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 58466 62500 125000 :=
  ChainAt.split (mid:=93604) (ChainAt.cons part_274 (ChainAt.cons part_275 (chain_276))) (ChainAt.cons part_287 (ChainAt.cons part_288 (ChainAt.cons part_289 (chain_290))))

private theorem chain_272 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 59990 62500 125000 :=
  ChainAt.cons part_272 (chain_273)

private theorem chain_19 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 165191 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))))))))) (ChainAt.cons part_263 (ChainAt.cons part_264 (ChainAt.cons part_265 (ChainAt.cons part_266 (ChainAt.cons part_267 (ChainAt.cons part_268 (ChainAt.cons part_269 (ChainAt.cons part_270 (ChainAt.cons part_271 (chain_272))))))))))

private theorem part_291 : entry 301 301 9 8 8 9 1064844 992075 25982 204260 185768 0 2 891659 125000 250000 = true := by
  decide +kernel

private theorem part_292 : entry 301 301 9 8 8 9 1064844 992075 25982 185768 175985 0 2 841564 125000 250000 = true := by
  decide +kernel

private theorem part_293 : entry 301 301 9 8 8 9 1064844 992075 25982 175985 165644 0 2 813583 125000 250000 = true := by
  decide +kernel

private theorem part_294 : entry 301 301 9 8 8 9 1064844 992075 25982 165644 157878 0 2 782705 125000 250000 = true := by
  decide +kernel

private theorem part_295 : entry 301 301 9 8 8 9 1064844 992075 25982 157878 150553 0 2 758523 125000 250000 = true := by
  decide +kernel

private theorem part_296 : entry 301 301 9 8 8 9 1064844 992075 25982 150553 140989 0 2 734830 125000 250000 = true := by
  decide +kernel

private theorem part_297 : entry 301 301 9 8 8 9 1064844 992075 25982 140989 127691 0 2 702426 125000 250000 = true := by
  decide +kernel

private theorem part_298 : entry 301 301 9 8 8 9 1064844 992075 25982 127691 113342 0 2 654062 125000 250000 = true := by
  decide +kernel

private theorem part_299 : entry 301 301 9 8 8 9 1064844 992075 25982 113342 99451 0 2 596301 125000 250000 = true := by
  decide +kernel

private theorem part_300 : entry 301 301 9 8 8 9 1064844 992075 25982 99451 85274 0 2 532598 125000 250000 = true := by
  decide +kernel

private theorem part_301 : entry 301 301 9 8 8 9 1064844 992075 25982 85274 72189 0 2 455016 125000 250000 = true := by
  decide +kernel

private theorem part_302 : entry 301 301 9 8 8 9 1064844 992075 25982 72189 60499 0 2 361532 125000 250000 = true := by
  decide +kernel

private theorem part_303 : entry 301 301 9 8 8 9 1064844 992075 25982 60499 43310 0 3 215633 125000 250000 = true := by
  decide +kernel

private theorem chain_304 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 43310 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 43310) < 125000)

private theorem chain_300 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 99451 125000 250000 :=
  ChainAt.cons part_300 (ChainAt.cons part_301 (ChainAt.cons part_302 (ChainAt.cons part_303 (chain_304))))

private theorem chain_9 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 204260 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19)))))))))) (ChainAt.cons part_291 (ChainAt.cons part_292 (ChainAt.cons part_293 (ChainAt.cons part_294 (ChainAt.cons part_295 (ChainAt.cons part_296 (ChainAt.cons part_297 (ChainAt.cons part_298 (ChainAt.cons part_299 (chain_300))))))))))

private theorem part_305 : entry 301 301 9 8 8 9 1064844 992075 25982 239480 205303 0 2 974736 250000 500000 = true := by
  decide +kernel

private theorem part_306 : entry 301 301 9 8 8 9 1064844 992075 25982 205303 189664 0 2 872779 250000 500000 = true := by
  decide +kernel

private theorem part_307 : entry 301 301 9 8 8 9 1064844 992075 25982 189664 184353 0 2 820041 250000 500000 = true := by
  decide +kernel

private theorem part_308 : entry 301 301 9 8 8 9 1064844 992075 25982 184353 177036 0 2 800977 250000 500000 = true := by
  decide +kernel

private theorem part_309 : entry 301 301 9 8 8 9 1064844 992075 25982 177036 165141 0 2 773569 250000 500000 = true := by
  decide +kernel

private theorem part_310 : entry 301 301 9 8 8 9 1064844 992075 25982 165141 149247 0 2 725631 250000 500000 = true := by
  decide +kernel

private theorem part_311 : entry 301 301 9 8 8 9 1064844 992075 25982 149247 126099 0 2 652694 250000 500000 = true := by
  decide +kernel

private theorem part_312 : entry 301 301 9 8 8 9 1064844 992075 25982 126099 95333 0 2 511977 250000 500000 = true := by
  decide +kernel

private theorem chain_313 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 95333 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 95333) < 250000)

private theorem chain_309 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 177036 250000 500000 :=
  ChainAt.cons part_309 (ChainAt.cons part_310 (ChainAt.cons part_311 (ChainAt.cons part_312 (chain_313))))

private theorem chain_4 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 239480 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))))) (ChainAt.cons part_305 (ChainAt.cons part_306 (ChainAt.cons part_307 (ChainAt.cons part_308 (chain_309)))))

private theorem part_314 : entry 301 301 9 8 8 9 1064844 992075 25982 254000 212122 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_315 : entry 301 301 9 8 8 9 1064844 992075 25982 212122 163551 0 2 817162 500000 1000000 = true := by
  decide +kernel

private theorem chain_316 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 163551 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163551) < 500000)

private theorem chain_0 : ChainAt 301 301 9 8 8 9 1064844 992075 25982 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4)))) (ChainAt.cons part_314 (ChainAt.cons part_315 (chain_316)))

private theorem covered : Covers 301 301 9 8 8 9 1064844 992075 25982 :=
  chain_0

private theorem checked : verify 301 8 9 9 1064844 992075 25982 1 = true := by
  decide +kernel

theorem closeK8H9B9N301M301 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 301 ≤ n) (hm : n ≤ 301) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 301) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
