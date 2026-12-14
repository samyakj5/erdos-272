module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 49 to 50. -/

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


private theorem part_0 : entry 320 339 50 8 8 49 951434 1117434 133013 254000 160918 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 50 8 8 49 951434 1117434 133013 160918 122066 0 4 805626 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 50 8 8 49 951434 1117434 133013 122066 111531 0 6 702093 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 50 8 8 49 951434 1117434 133013 111531 107819 0 6 671260 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 50 8 8 49 951434 1117434 133013 107819 103886 0 7 660051 0 122931 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 50 8 8 49 951434 1117434 133013 103886 94571 0 8 647962 0 61465 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 50 8 8 49 951434 1117434 133013 94571 92868 2 8 618382 0 61465 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 50 8 8 49 951434 1117434 133013 92868 0 2 8 612820 0 61465 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 50 8 8 49 951434 1117434 133013 103886 101228 0 7 609218 61465 122931 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 50 8 8 49 951434 1117434 133013 101228 95606 0 8 599365 61465 92198 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 50 8 8 49 951434 1117434 133013 95606 93509 2 8 577900 61465 92198 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 50 8 8 49 951434 1117434 133013 93509 91234 2 8 569660 61465 92198 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 50 8 8 49 951434 1117434 133013 91234 88847 2 8 560566 61465 92198 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 50 8 8 49 951434 1117434 133013 88847 0 2 8 550841 61465 92198 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 101228 61465 92198 :=
  ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.endAt part_16))))

private theorem part_17 : entry 320 339 50 8 8 49 951434 1117434 133013 101228 99525 0 7 574089 92198 122931 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 50 8 8 49 951434 1117434 133013 99525 97622 0 6 566918 92198 107564 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 50 8 8 49 951434 1117434 133013 97622 96064 2 6 558774 92198 107564 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 50 8 8 49 951434 1117434 133013 96064 91763 2 7 551998 92198 99881 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 50 8 8 49 951434 1117434 133013 91763 87499 2 7 532747 92198 99881 = true := by
  decide +kernel

private theorem part_24 : entry 320 339 50 8 8 49 951434 1117434 133013 87499 0 2 7 512786 92198 99881 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 50 8 8 49 951434 1117434 133013 96064 93550 2 6 544203 99881 107564 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 50 8 8 49 951434 1117434 133013 93550 91276 2 6 532650 99881 107564 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 50 8 8 49 951434 1117434 133013 91276 89190 2 6 521926 99881 107564 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 50 8 8 49 951434 1117434 133013 89190 87323 2 6 511840 99881 107564 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 50 8 8 49 951434 1117434 133013 87323 85259 2 6 502598 99881 103722 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 50 8 8 49 951434 1117434 133013 85259 83454 2 8 492125 99881 103722 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 50 8 8 49 951434 1117434 133013 83454 0 2 8 482729 99881 103722 = true := by
  decide +kernel

private theorem chain_30 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 87323 99881 103722 :=
  ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.endAt part_32))

private theorem part_33 : entry 320 339 50 8 8 49 951434 1117434 133013 87323 85251 2 8 497705 103722 107564 = true := by
  decide +kernel

private theorem part_34 : entry 320 339 50 8 8 49 951434 1117434 133013 85251 83400 2 8 486949 103722 107564 = true := by
  decide +kernel

private theorem part_35 : entry 320 339 50 8 8 49 951434 1117434 133013 83400 0 2 8 477076 103722 107564 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 87323 103722 107564 :=
  ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.endAt part_35))

private theorem chain_29 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 87323 99881 107564 :=
  ChainAt.split (mid:=103722) (chain_30) (chain_33)

private theorem chain_21 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 96064 92198 107564 :=
  ChainAt.split (mid:=99881) (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.endAt part_24))) (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))))

private theorem part_37 : entry 320 339 50 8 8 49 951434 1117434 133013 99525 98168 2 7 551968 107564 115247 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 50 8 8 49 951434 1117434 133013 98168 96478 2 7 545771 107564 115247 = true := by
  decide +kernel

private theorem part_39 : entry 320 339 50 8 8 49 951434 1117434 133013 96478 95215 2 7 537928 107564 115247 = true := by
  decide +kernel

private theorem part_40 : entry 320 339 50 8 8 49 951434 1117434 133013 95215 93637 2 8 531971 107564 115247 = true := by
  decide +kernel

private theorem part_41 : entry 320 339 50 8 8 49 951434 1117434 133013 93637 91866 2 7 524408 107564 115247 = true := by
  decide +kernel

private theorem part_42 : entry 320 339 50 8 8 49 951434 1117434 133013 91866 90605 2 8 515752 107564 115247 = true := by
  decide +kernel

private theorem part_43 : entry 320 339 50 8 8 49 951434 1117434 133013 90605 89092 2 8 509473 107564 115247 = true := by
  decide +kernel

private theorem part_45 : entry 320 339 50 8 8 49 951434 1117434 133013 89092 87352 2 8 501808 107564 111405 = true := by
  decide +kernel

private theorem part_46 : entry 320 339 50 8 8 49 951434 1117434 133013 87352 85576 2 8 492802 107564 111405 = true := by
  decide +kernel

private theorem part_47 : entry 320 339 50 8 8 49 951434 1117434 133013 85576 83892 2 8 483385 107564 111405 = true := by
  decide +kernel

private theorem part_48 : entry 320 339 50 8 8 49 951434 1117434 133013 83892 0 2 8 474230 107564 111405 = true := by
  decide +kernel

private theorem part_49 : entry 320 339 50 8 8 49 951434 1117434 133013 89092 87115 2 8 496798 111405 115247 = true := by
  decide +kernel

private theorem part_50 : entry 320 339 50 8 8 49 951434 1117434 133013 87115 85201 2 8 486305 111405 115247 = true := by
  decide +kernel

private theorem part_51 : entry 320 339 50 8 8 49 951434 1117434 133013 85201 83886 2 8 475856 111405 115247 = true := by
  decide +kernel

private theorem part_52 : entry 320 339 50 8 8 49 951434 1117434 133013 83886 0 2 8 468498 111405 115247 = true := by
  decide +kernel

private theorem chain_44 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 89092 107564 115247 :=
  ChainAt.split (mid:=111405) (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.endAt part_48)))) (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.endAt part_52))))

private theorem part_53 : entry 320 339 50 8 8 49 951434 1117434 133013 99525 98035 2 7 543891 115247 122931 = true := by
  decide +kernel

private theorem part_54 : entry 320 339 50 8 8 49 951434 1117434 133013 98035 96273 2 7 536825 115247 122931 = true := by
  decide +kernel

private theorem part_55 : entry 320 339 50 8 8 49 951434 1117434 133013 96273 95006 2 7 528313 115247 122931 = true := by
  decide +kernel

private theorem part_56 : entry 320 339 50 8 8 49 951434 1117434 133013 95006 93476 2 8 522081 115247 122931 = true := by
  decide +kernel

private theorem part_57 : entry 320 339 50 8 8 49 951434 1117434 133013 93476 92269 2 8 514425 115247 122931 = true := by
  decide +kernel

private theorem part_58 : entry 320 339 50 8 8 49 951434 1117434 133013 92269 90914 2 8 508279 115247 122931 = true := by
  decide +kernel

private theorem part_60 : entry 320 339 50 8 8 49 951434 1117434 133013 90914 89184 2 8 501261 115247 119089 = true := by
  decide +kernel

private theorem part_61 : entry 320 339 50 8 8 49 951434 1117434 133013 89184 87537 2 8 492110 115247 119089 = true := by
  decide +kernel

private theorem part_62 : entry 320 339 50 8 8 49 951434 1117434 133013 87537 85858 2 8 483185 115247 119089 = true := by
  decide +kernel

private theorem part_63 : entry 320 339 50 8 8 49 951434 1117434 133013 85858 84299 2 8 473856 115247 119089 = true := by
  decide +kernel

private theorem part_64 : entry 320 339 50 8 8 49 951434 1117434 133013 84299 0 2 8 464968 115247 119089 = true := by
  decide +kernel

private theorem chain_60 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90914 115247 119089 :=
  ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.endAt part_64))))

private theorem part_65 : entry 320 339 50 8 8 49 951434 1117434 133013 90914 88968 2 8 496135 119089 122931 = true := by
  decide +kernel

private theorem part_66 : entry 320 339 50 8 8 49 951434 1117434 133013 88968 87229 2 8 485571 119089 122931 = true := by
  decide +kernel

private theorem part_67 : entry 320 339 50 8 8 49 951434 1117434 133013 87229 85932 2 8 475864 119089 122931 = true := by
  decide +kernel

private theorem part_68 : entry 320 339 50 8 8 49 951434 1117434 133013 85932 84641 2 8 468447 119089 122931 = true := by
  decide +kernel

private theorem part_69 : entry 320 339 50 8 8 49 951434 1117434 133013 84641 0 2 8 460903 119089 122931 = true := by
  decide +kernel

private theorem chain_65 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90914 119089 122931 :=
  ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.endAt part_69))))

private theorem chain_59 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90914 115247 122931 :=
  ChainAt.split (mid:=119089) (chain_60) (chain_65)

private theorem chain_36 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 99525 107564 122931 :=
  ChainAt.split (mid:=115247) (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (chain_44)))))))) (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (chain_59)))))))

private theorem chain_18 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 99525 92198 122931 :=
  ChainAt.split (mid:=107564) (ChainAt.cons part_19 (ChainAt.cons part_20 (chain_21))) (chain_36)

private theorem chain_17 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 101228 92198 122931 :=
  ChainAt.cons part_17 (chain_18)

private theorem chain_11 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 101228 61465 122931 :=
  ChainAt.split (mid:=92198) (chain_12) (chain_17)

private theorem chain_6 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 103886 0 122931 :=
  ChainAt.split (mid:=61465) (ChainAt.cons part_7 (ChainAt.cons part_8 (ChainAt.endAt part_9))) (ChainAt.cons part_10 (chain_11))

private theorem part_70 : entry 320 339 50 8 8 49 951434 1117434 133013 107819 102912 0 7 574067 122931 1000000 = true := by
  decide +kernel

private theorem part_71 : entry 320 339 50 8 8 49 951434 1117434 133013 102912 101454 0 7 551587 122931 1000000 = true := by
  decide +kernel

private theorem part_73 : entry 320 339 50 8 8 49 951434 1117434 133013 101454 99853 0 7 544674 122931 176049 = true := by
  decide +kernel

private theorem part_76 : entry 320 339 50 8 8 49 951434 1117434 133013 99853 98439 0 7 536950 122931 136210 = true := by
  decide +kernel

private theorem part_78 : entry 320 339 50 8 8 49 951434 1117434 133013 98439 96933 2 7 530006 122931 129570 = true := by
  decide +kernel

private theorem part_79 : entry 320 339 50 8 8 49 951434 1117434 133013 96933 95221 2 8 522475 122931 129570 = true := by
  decide +kernel

private theorem part_80 : entry 320 339 50 8 8 49 951434 1117434 133013 95221 93935 2 8 513737 122931 129570 = true := by
  decide +kernel

private theorem part_81 : entry 320 339 50 8 8 49 951434 1117434 133013 93935 92427 2 8 507041 122931 129570 = true := by
  decide +kernel

private theorem part_82 : entry 320 339 50 8 8 49 951434 1117434 133013 92427 90879 2 8 499036 122931 129570 = true := by
  decide +kernel

private theorem part_84 : entry 320 339 50 8 8 49 951434 1117434 133013 90879 89103 2 8 490636 122931 126250 = true := by
  decide +kernel

private theorem part_85 : entry 320 339 50 8 8 49 951434 1117434 133013 89103 87500 2 8 480754 122931 126250 = true := by
  decide +kernel

private theorem part_86 : entry 320 339 50 8 8 49 951434 1117434 133013 87500 85888 2 8 471591 122931 126250 = true := by
  decide +kernel

private theorem part_87 : entry 320 339 50 8 8 49 951434 1117434 133013 85888 84442 2 8 462126 122931 126250 = true := by
  decide +kernel

private theorem part_88 : entry 320 339 50 8 8 49 951434 1117434 133013 84442 0 2 8 453402 122931 126250 = true := by
  decide +kernel

private theorem chain_84 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90879 122931 126250 :=
  ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (ChainAt.cons part_87 (ChainAt.endAt part_88))))

private theorem part_89 : entry 320 339 50 8 8 49 951434 1117434 133013 90879 88465 2 8 485892 126250 129570 = true := by
  decide +kernel

private theorem part_90 : entry 320 339 50 8 8 49 951434 1117434 133013 88465 86429 2 8 472074 126250 129570 = true := by
  decide +kernel

private theorem part_91 : entry 320 339 50 8 8 49 951434 1117434 133013 86429 0 2 8 459971 126250 129570 = true := by
  decide +kernel

private theorem chain_89 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90879 126250 129570 :=
  ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.endAt part_91))

private theorem chain_83 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 90879 122931 129570 :=
  ChainAt.split (mid:=126250) (chain_84) (chain_89)

private theorem part_92 : entry 320 339 50 8 8 49 951434 1117434 133013 98439 96117 2 8 522012 129570 136210 = true := by
  decide +kernel

private theorem part_93 : entry 320 339 50 8 8 49 951434 1117434 133013 96117 93834 2 8 509888 129570 136210 = true := by
  decide +kernel

private theorem part_94 : entry 320 339 50 8 8 49 951434 1117434 133013 93834 91636 2 8 497575 129570 136210 = true := by
  decide +kernel

private theorem part_95 : entry 320 339 50 8 8 49 951434 1117434 133013 91636 89695 2 8 485314 129570 136210 = true := by
  decide +kernel

private theorem part_96 : entry 320 339 50 8 8 49 951434 1117434 133013 89695 87884 2 8 474121 129570 136210 = true := by
  decide +kernel

private theorem part_97 : entry 320 339 50 8 8 49 951434 1117434 133013 87884 86623 2 8 463335 129570 136210 = true := by
  decide +kernel

private theorem part_98 : entry 320 339 50 8 8 49 951434 1117434 133013 86623 0 2 8 455612 129570 136210 = true := by
  decide +kernel

private theorem chain_77 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 98439 122931 136210 :=
  ChainAt.split (mid:=129570) (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (chain_83)))))) (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (ChainAt.endAt part_98)))))))

private theorem part_99 : entry 320 339 50 8 8 49 951434 1117434 133013 99853 96873 0 8 521048 136210 149490 = true := by
  decide +kernel

private theorem part_100 : entry 320 339 50 8 8 49 951434 1117434 133013 96873 95417 2 8 505092 136210 149490 = true := by
  decide +kernel

private theorem part_101 : entry 320 339 50 8 8 49 951434 1117434 133013 95417 93917 2 8 497037 136210 149490 = true := by
  decide +kernel

private theorem part_103 : entry 320 339 50 8 8 49 951434 1117434 133013 93917 91531 2 8 488545 136210 142850 = true := by
  decide +kernel

private theorem part_104 : entry 320 339 50 8 8 49 951434 1117434 133013 91531 89085 2 8 474593 136210 142850 = true := by
  decide +kernel

private theorem part_105 : entry 320 339 50 8 8 49 951434 1117434 133013 89085 0 2 8 459659 136210 142850 = true := by
  decide +kernel

private theorem part_106 : entry 320 339 50 8 8 49 951434 1117434 133013 93917 90763 2 8 478411 142850 149490 = true := by
  decide +kernel

private theorem part_107 : entry 320 339 50 8 8 49 951434 1117434 133013 90763 0 2 8 458847 142850 149490 = true := by
  decide +kernel

private theorem chain_102 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 93917 136210 149490 :=
  ChainAt.split (mid:=142850) (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.endAt part_105))) (ChainAt.cons part_106 (ChainAt.endAt part_107))

private theorem chain_75 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 99853 122931 149490 :=
  ChainAt.split (mid:=136210) (ChainAt.cons part_76 (chain_77)) (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (chain_102))))

private theorem part_108 : entry 320 339 50 8 8 49 951434 1117434 133013 99853 95979 0 8 503223 149490 176049 = true := by
  decide +kernel

private theorem part_110 : entry 320 339 50 8 8 49 951434 1117434 133013 95979 93706 2 8 480366 149490 162769 = true := by
  decide +kernel

private theorem part_111 : entry 320 339 50 8 8 49 951434 1117434 133013 93706 91634 2 8 466179 149490 162769 = true := by
  decide +kernel

private theorem part_112 : entry 320 339 50 8 8 49 951434 1117434 133013 91634 0 2 8 452663 149490 162769 = true := by
  decide +kernel

private theorem part_113 : entry 320 339 50 8 8 49 951434 1117434 133013 95979 93633 2 8 457431 162769 176049 = true := by
  decide +kernel

private theorem part_114 : entry 320 339 50 8 8 49 951434 1117434 133013 93633 91627 2 8 440854 162769 176049 = true := by
  decide +kernel

private theorem part_115 : entry 320 339 50 8 8 49 951434 1117434 133013 91627 0 2 8 425841 162769 176049 = true := by
  decide +kernel

private theorem chain_109 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 95979 149490 176049 :=
  ChainAt.split (mid:=162769) (ChainAt.cons part_110 (ChainAt.cons part_111 (ChainAt.endAt part_112))) (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.endAt part_115)))

private theorem chain_74 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 99853 122931 176049 :=
  ChainAt.split (mid:=149490) (chain_75) (ChainAt.cons part_108 (chain_109))

private theorem part_116 : entry 320 339 50 8 8 49 951434 1117434 133013 101454 96117 0 7 470435 176049 1000000 = true := by
  decide +kernel

private theorem part_117 : entry 320 339 50 8 8 49 951434 1117434 133013 96117 94182 0 8 431104 176049 1000000 = true := by
  decide +kernel

private theorem part_119 : entry 320 339 50 8 8 49 951434 1117434 133013 94182 0 2 8 415229 176049 193287 = true := by
  decide +kernel

private theorem part_120 : entry 320 339 50 8 8 49 951434 1117434 133013 94182 0 0 8 362495 193287 1000000 = true := by
  decide +kernel

private theorem chain_118 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 94182 176049 1000000 :=
  ChainAt.split (mid:=193287) (ChainAt.endAt part_119) (ChainAt.endAt part_120)

private theorem chain_117 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 96117 176049 1000000 :=
  ChainAt.cons part_117 (chain_118)

private theorem chain_72 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 101454 122931 1000000 :=
  ChainAt.split (mid:=176049) (ChainAt.cons part_73 (chain_74)) (ChainAt.cons part_116 (chain_117))

private theorem chain_4 : ChainAt 320 339 50 8 8 49 951434 1117434 133013 107819 0 1000000 :=
  ChainAt.split (mid:=122931) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_70 (ChainAt.cons part_71 (chain_72)))

private theorem covered : Covers 320 339 50 8 8 49 951434 1117434 133013 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 8 50 49 951434 1117434 133013 20 = true := by
  decide +kernel

theorem closeK8H49B50N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 49 ≤ B.card) (hu : B.card ≤ 50) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 49) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
