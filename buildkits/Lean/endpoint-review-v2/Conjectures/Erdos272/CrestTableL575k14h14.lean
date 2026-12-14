module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k14h14 : Mid.Policy := ⟨575, 631, 8, 5, 9497, 97557, false⟩

private theorem gainL575k14h14 : WorstPoint.Gram.checkGain true 13 30621 575 57 = true := by
  decide +kernel

private theorem tollL575k14h14 : WorstPoint.crestToll policyL575k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k14h14_0 : entry false policyL575k14h14 14 14 254000 157216 2 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_1 : entry false policyL575k14h14 14 14 157216 134124 3 1589531 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_2 : entry false policyL575k14h14 14 14 134124 121019 3 1468429 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_3 : entry false policyL575k14h14 14 14 121019 107276 3 1395023 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_4 : entry false policyL575k14h14 14 14 107276 96227 3 1313633 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_5 : entry false policyL575k14h14 14 14 96227 88616 3 1244331 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_6 : entry false policyL575k14h14 14 14 88616 83207 3 1194249 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_7 : entry false policyL575k14h14 14 14 83207 79419 3 1157337 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_8 : entry false policyL575k14h14 14 14 79419 76958 3 1130767 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_9 : entry false policyL575k14h14 14 14 76958 75275 3 1113165 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_10 : entry false policyL575k14h14 14 14 75275 73824 3 1100963 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_11 : entry false policyL575k14h14 14 14 73824 72861 3 1090335 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_12 : entry false policyL575k14h14 14 14 72861 72224 3 1083223 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_13 : entry false policyL575k14h14 14 14 72224 71814 3 1078493 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_14 : entry false policyL575k14h14 14 14 71814 71555 3 1075437 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_15 : entry false policyL575k14h14 14 14 71555 71335 3 1073503 0 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_17 : entry false policyL575k14h14 14 14 71335 66316 3 1071857 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_18 : entry false policyL575k14h14 14 14 66316 63678 3 1033587 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_19 : entry false policyL575k14h14 14 14 63678 61868 4 1012893 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_20 : entry false policyL575k14h14 14 14 61868 60431 4 998443 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_21 : entry false policyL575k14h14 14 14 60431 59404 4 986821 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_22 : entry false policyL575k14h14 14 14 59404 58588 4 978429 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_23 : entry false policyL575k14h14 14 14 58588 57728 4 971711 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_24 : entry false policyL575k14h14 14 14 57728 57035 4 964579 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_25 : entry false policyL575k14h14 14 14 57035 56496 4 958793 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_26 : entry false policyL575k14h14 14 14 56496 56092 4 954267 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_27 : entry false policyL575k14h14 14 14 56092 55797 4 950861 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_28 : entry false policyL575k14h14 14 14 55797 55535 4 948367 0 77312 = true := by
  decide +kernel

private theorem partL575k14h14_30 : entry false policyL575k14h14 14 14 55535 52416 4 946147 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_31 : entry false policyL575k14h14 14 14 52416 49994 4 919293 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_32 : entry false policyL575k14h14 14 14 49994 48083 4 897885 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_33 : entry false policyL575k14h14 14 14 48083 46516 4 880625 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_34 : entry false policyL575k14h14 14 14 46516 45249 4 866215 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_35 : entry false policyL575k14h14 14 14 45249 44196 4 854385 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_36 : entry false policyL575k14h14 14 14 44196 43383 4 844425 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_37 : entry false policyL575k14h14 14 14 43383 42707 4 836655 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_38 : entry false policyL575k14h14 14 14 42707 42194 4 830139 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_39 : entry false policyL575k14h14 14 14 42194 41743 4 825159 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_40 : entry false policyL575k14h14 14 14 41743 41365 4 820757 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_41 : entry false policyL575k14h14 14 14 41365 40975 4 817047 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_42 : entry false policyL575k14h14 14 14 40975 40679 4 813203 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_43 : entry false policyL575k14h14 14 14 40679 40425 4 810273 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_44 : entry false policyL575k14h14 14 14 40425 40201 4 807751 0 38656 = true := by
  decide +kernel

private theorem partL575k14h14_46 : entry false policyL575k14h14 14 14 40201 38463 4 805519 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_47 : entry false policyL575k14h14 14 14 38463 37031 4 787991 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_48 : entry false policyL575k14h14 14 14 37031 35815 4 773249 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_49 : entry false policyL575k14h14 14 14 35815 34822 4 760507 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_50 : entry false policyL575k14h14 14 14 34822 33954 4 749939 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_51 : entry false policyL575k14h14 14 14 33954 33149 4 740577 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_52 : entry false policyL575k14h14 14 14 33149 32517 4 731787 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_53 : entry false policyL575k14h14 14 14 32517 31991 4 724811 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_54 : entry false policyL575k14h14 14 14 31991 31536 4 718953 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_55 : entry false policyL575k14h14 14 14 31536 31118 4 713847 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_56 : entry false policyL575k14h14 14 14 31118 30787 4 709123 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_57 : entry false policyL575k14h14 14 14 30787 30512 4 705361 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_58 : entry false policyL575k14h14 14 14 30512 30249 4 702219 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_59 : entry false policyL575k14h14 14 14 30249 29999 4 699201 0 19328 = true := by
  decide +kernel

private theorem partL575k14h14_61 : entry false policyL575k14h14 14 14 29999 29060 4 696321 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_62 : entry false policyL575k14h14 14 14 29060 28270 4 685391 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_63 : entry false policyL575k14h14 14 14 28270 27537 4 676059 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_64 : entry false policyL575k14h14 14 14 27537 26898 4 667283 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_65 : entry false policyL575k14h14 14 14 26898 26342 4 659537 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_66 : entry false policyL575k14h14 14 14 26342 25905 4 652721 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_67 : entry false policyL575k14h14 14 14 25905 25490 4 647313 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_68 : entry false policyL575k14h14 14 14 25490 25081 4 642135 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_69 : entry false policyL575k14h14 14 14 25081 24738 4 636991 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_70 : entry false policyL575k14h14 14 14 24738 24425 4 632645 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_71 : entry false policyL575k14h14 14 14 24425 24159 4 628651 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_72 : entry false policyL575k14h14 14 14 24159 23924 4 625239 0 9664 = true := by
  decide +kernel

private theorem partL575k14h14_74 : entry false policyL575k14h14 14 14 23924 23368 4 622207 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_75 : entry false policyL575k14h14 14 14 23368 22835 4 614975 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_76 : entry false policyL575k14h14 14 14 22835 22365 4 607963 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_77 : entry false policyL575k14h14 14 14 22365 21406 3 1056863658570 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_78 : entry false policyL575k14h14 14 14 21406 18807 3 1061637650378 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_79 : entry false policyL575k14h14 14 14 18807 11716 3 1074643626708 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_80 : entry false policyL575k14h14 14 14 11716 0 3 1110683547154 0 4832 = true := by
  decide +kernel

private theorem partL575k14h14_81 : entry false policyL575k14h14 14 14 23924 23111 4 599879 4832 9664 = true := by
  decide +kernel

private theorem partL575k14h14_82 : entry false policyL575k14h14 14 14 23111 22367 4 588687 4832 9664 = true := by
  decide +kernel

private theorem partL575k14h14_83 : entry false policyL575k14h14 14 14 22367 20680 3 1037329615578 4832 9664 = true := by
  decide +kernel

private theorem partL575k14h14_84 : entry false policyL575k14h14 14 14 20680 16061 3 1045699599536 4832 9664 = true := by
  decide +kernel

private theorem partL575k14h14_85 : entry false policyL575k14h14 14 14 16061 3136 3 1068845549366 4832 9664 = true := by
  decide +kernel

private theorem partL575k14h14_86 : entry false policyL575k14h14 14 14 3136 0 2 120940 4832 9664 = true := by
  decide +kernel

private theorem chainL575k14h14_73 : ChainAt false policyL575k14h14 14 14 23924 0 9664 :=
  ChainAt.split (mid:=4832) (ChainAt.cons partL575k14h14_74 (ChainAt.cons partL575k14h14_75 (ChainAt.cons partL575k14h14_76 (ChainAt.cons partL575k14h14_77 (ChainAt.cons partL575k14h14_78 (ChainAt.cons partL575k14h14_79 (ChainAt.endAt partL575k14h14_80))))))) (ChainAt.cons partL575k14h14_81 (ChainAt.cons partL575k14h14_82 (ChainAt.cons partL575k14h14_83 (ChainAt.cons partL575k14h14_84 (ChainAt.cons partL575k14h14_85 (ChainAt.endAt partL575k14h14_86))))))

private theorem chainL575k14h14_69 : ChainAt false policyL575k14h14 14 14 25081 0 9664 :=
  ChainAt.cons partL575k14h14_69 (ChainAt.cons partL575k14h14_70 (ChainAt.cons partL575k14h14_71 (ChainAt.cons partL575k14h14_72 (chainL575k14h14_73))))

private theorem partL575k14h14_87 : entry false policyL575k14h14 14 14 29999 28716 4 657699 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_88 : entry false policyL575k14h14 14 14 28716 27577 4 641321 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_89 : entry false policyL575k14h14 14 14 27577 26548 4 626407 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_90 : entry false policyL575k14h14 14 14 26548 25642 4 612611 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_91 : entry false policyL575k14h14 14 14 25642 24795 4 600191 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_92 : entry false policyL575k14h14 14 14 24795 24001 4 588333 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_93 : entry false policyL575k14h14 14 14 24001 23278 4 576985 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_94 : entry false policyL575k14h14 14 14 23278 22609 4 566447 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_95 : entry false policyL575k14h14 14 14 22609 22001 4 556511 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_96 : entry false policyL575k14h14 14 14 22001 21018 3 1019667566984 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_97 : entry false policyL575k14h14 14 14 21018 18403 3 1024525556626 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_98 : entry false policyL575k14h14 14 14 18403 11264 3 1037519526736 9664 19328 = true := by
  decide +kernel

private theorem partL575k14h14_99 : entry false policyL575k14h14 14 14 11264 0 2 344220 9664 19328 = true := by
  decide +kernel

private theorem chainL575k14h14_95 : ChainAt false policyL575k14h14 14 14 22609 9664 19328 :=
  ChainAt.cons partL575k14h14_95 (ChainAt.cons partL575k14h14_96 (ChainAt.cons partL575k14h14_97 (ChainAt.cons partL575k14h14_98 (ChainAt.endAt partL575k14h14_99))))

private theorem chainL575k14h14_60 : ChainAt false policyL575k14h14 14 14 29999 0 19328 :=
  ChainAt.split (mid:=9664) (ChainAt.cons partL575k14h14_61 (ChainAt.cons partL575k14h14_62 (ChainAt.cons partL575k14h14_63 (ChainAt.cons partL575k14h14_64 (ChainAt.cons partL575k14h14_65 (ChainAt.cons partL575k14h14_66 (ChainAt.cons partL575k14h14_67 (ChainAt.cons partL575k14h14_68 (chainL575k14h14_69))))))))) (ChainAt.cons partL575k14h14_87 (ChainAt.cons partL575k14h14_88 (ChainAt.cons partL575k14h14_89 (ChainAt.cons partL575k14h14_90 (ChainAt.cons partL575k14h14_91 (ChainAt.cons partL575k14h14_92 (ChainAt.cons partL575k14h14_93 (ChainAt.cons partL575k14h14_94 (chainL575k14h14_95)))))))))

private theorem chainL575k14h14_55 : ChainAt false policyL575k14h14 14 14 31536 0 19328 :=
  ChainAt.cons partL575k14h14_55 (ChainAt.cons partL575k14h14_56 (ChainAt.cons partL575k14h14_57 (ChainAt.cons partL575k14h14_58 (ChainAt.cons partL575k14h14_59 (chainL575k14h14_60)))))

private theorem partL575k14h14_100 : entry false policyL575k14h14 14 14 40201 38152 4 742229 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_101 : entry false policyL575k14h14 14 14 38152 36353 4 718409 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_102 : entry false policyL575k14h14 14 14 36353 34718 4 696781 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_103 : entry false policyL575k14h14 14 14 34718 33268 4 676485 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_104 : entry false policyL575k14h14 14 14 33268 31899 4 657927 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_105 : entry false policyL575k14h14 14 14 31899 30693 4 639875 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_106 : entry false policyL575k14h14 14 14 30693 29588 4 623509 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_107 : entry false policyL575k14h14 14 14 29588 28565 4 608099 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_108 : entry false policyL575k14h14 14 14 28565 27630 4 593449 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_109 : entry false policyL575k14h14 14 14 27630 26760 4 579709 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_110 : entry false policyL575k14h14 14 14 26760 25923 4 566601 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_111 : entry false policyL575k14h14 14 14 25923 25120 4 553673 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_112 : entry false policyL575k14h14 14 14 25120 24338 4 540957 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_113 : entry false policyL575k14h14 14 14 24338 23608 4 528253 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_114 : entry false policyL575k14h14 14 14 23608 22844 4 516087 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_115 : entry false policyL575k14h14 14 14 22844 22112 4 503009 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_116 : entry false policyL575k14h14 14 14 22112 21393 4 490121 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_117 : entry false policyL575k14h14 14 14 21393 20321 3 477090 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_118 : entry false policyL575k14h14 14 14 20321 16798 3 456904 19328 38656 = true := by
  decide +kernel

private theorem partL575k14h14_119 : entry false policyL575k14h14 14 14 16798 4590 3 382224 19328 38656 = true := by
  decide +kernel

private theorem chainL575k14h14_120 : ChainAt false policyL575k14h14 14 14 4590 19328 38656 :=
  ChainAt.close (by decide +kernel : min 38656 (Maple.exteriorCost 4590) < 19328)

private theorem chainL575k14h14_109 : ChainAt false policyL575k14h14 14 14 27630 19328 38656 :=
  ChainAt.cons partL575k14h14_109 (ChainAt.cons partL575k14h14_110 (ChainAt.cons partL575k14h14_111 (ChainAt.cons partL575k14h14_112 (ChainAt.cons partL575k14h14_113 (ChainAt.cons partL575k14h14_114 (ChainAt.cons partL575k14h14_115 (ChainAt.cons partL575k14h14_116 (ChainAt.cons partL575k14h14_117 (ChainAt.cons partL575k14h14_118 (ChainAt.cons partL575k14h14_119 (chainL575k14h14_120)))))))))))

private theorem chainL575k14h14_45 : ChainAt false policyL575k14h14 14 14 40201 0 38656 :=
  ChainAt.split (mid:=19328) (ChainAt.cons partL575k14h14_46 (ChainAt.cons partL575k14h14_47 (ChainAt.cons partL575k14h14_48 (ChainAt.cons partL575k14h14_49 (ChainAt.cons partL575k14h14_50 (ChainAt.cons partL575k14h14_51 (ChainAt.cons partL575k14h14_52 (ChainAt.cons partL575k14h14_53 (ChainAt.cons partL575k14h14_54 (chainL575k14h14_55)))))))))) (ChainAt.cons partL575k14h14_100 (ChainAt.cons partL575k14h14_101 (ChainAt.cons partL575k14h14_102 (ChainAt.cons partL575k14h14_103 (ChainAt.cons partL575k14h14_104 (ChainAt.cons partL575k14h14_105 (ChainAt.cons partL575k14h14_106 (ChainAt.cons partL575k14h14_107 (ChainAt.cons partL575k14h14_108 (chainL575k14h14_109))))))))))

private theorem chainL575k14h14_41 : ChainAt false policyL575k14h14 14 14 41365 0 38656 :=
  ChainAt.cons partL575k14h14_41 (ChainAt.cons partL575k14h14_42 (ChainAt.cons partL575k14h14_43 (ChainAt.cons partL575k14h14_44 (chainL575k14h14_45))))

private theorem partL575k14h14_121 : entry false policyL575k14h14 14 14 55535 52193 4 845865 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_122 : entry false policyL575k14h14 14 14 52193 49298 4 810081 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_123 : entry false policyL575k14h14 14 14 49298 46897 4 777601 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_124 : entry false policyL575k14h14 14 14 46897 44689 4 749465 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_125 : entry false policyL575k14h14 14 14 44689 42718 4 722503 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_126 : entry false policyL575k14h14 14 14 42718 40987 4 697441 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_127 : entry false policyL575k14h14 14 14 40987 39265 4 674559 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_128 : entry false policyL575k14h14 14 14 39265 37679 4 650885 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_129 : entry false policyL575k14h14 14 14 37679 36097 4 628175 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_130 : entry false policyL575k14h14 14 14 36097 34359 4 604543 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_131 : entry false policyL575k14h14 14 14 34359 32259 4 577285 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_132 : entry false policyL575k14h14 14 14 32259 29821 4 542205 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_133 : entry false policyL575k14h14 14 14 29821 26814 4 497795 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_134 : entry false policyL575k14h14 14 14 26814 22900 4 435441 38656 77312 = true := by
  decide +kernel

private theorem partL575k14h14_135 : entry false policyL575k14h14 14 14 22900 17271 3 332078 38656 77312 = true := by
  decide +kernel

private theorem chainL575k14h14_136 : ChainAt false policyL575k14h14 14 14 17271 38656 77312 :=
  ChainAt.close (by decide +kernel : min 77312 (Maple.exteriorCost 17271) < 38656)

private theorem chainL575k14h14_132 : ChainAt false policyL575k14h14 14 14 32259 38656 77312 :=
  ChainAt.cons partL575k14h14_132 (ChainAt.cons partL575k14h14_133 (ChainAt.cons partL575k14h14_134 (ChainAt.cons partL575k14h14_135 (chainL575k14h14_136))))

private theorem chainL575k14h14_29 : ChainAt false policyL575k14h14 14 14 55535 0 77312 :=
  ChainAt.split (mid:=38656) (ChainAt.cons partL575k14h14_30 (ChainAt.cons partL575k14h14_31 (ChainAt.cons partL575k14h14_32 (ChainAt.cons partL575k14h14_33 (ChainAt.cons partL575k14h14_34 (ChainAt.cons partL575k14h14_35 (ChainAt.cons partL575k14h14_36 (ChainAt.cons partL575k14h14_37 (ChainAt.cons partL575k14h14_38 (ChainAt.cons partL575k14h14_39 (ChainAt.cons partL575k14h14_40 (chainL575k14h14_41)))))))))))) (ChainAt.cons partL575k14h14_121 (ChainAt.cons partL575k14h14_122 (ChainAt.cons partL575k14h14_123 (ChainAt.cons partL575k14h14_124 (ChainAt.cons partL575k14h14_125 (ChainAt.cons partL575k14h14_126 (ChainAt.cons partL575k14h14_127 (ChainAt.cons partL575k14h14_128 (ChainAt.cons partL575k14h14_129 (ChainAt.cons partL575k14h14_130 (ChainAt.cons partL575k14h14_131 (chainL575k14h14_132))))))))))))

private theorem chainL575k14h14_27 : ChainAt false policyL575k14h14 14 14 56092 0 77312 :=
  ChainAt.cons partL575k14h14_27 (ChainAt.cons partL575k14h14_28 (chainL575k14h14_29))

private theorem partL575k14h14_137 : entry false policyL575k14h14 14 14 71335 67545 3 897577 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_138 : entry false policyL575k14h14 14 14 67545 63622 4 855369 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_139 : entry false policyL575k14h14 14 14 63622 59136 4 808801 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_140 : entry false policyL575k14h14 14 14 59136 54093 4 751085 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_141 : entry false policyL575k14h14 14 14 54093 48216 4 678617 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_142 : entry false policyL575k14h14 14 14 48216 40641 4 578693 77312 1000000 = true := by
  decide +kernel

private theorem partL575k14h14_143 : entry false policyL575k14h14 14 14 40641 28886 4 394077 77312 1000000 = true := by
  decide +kernel

private theorem chainL575k14h14_144 : ChainAt false policyL575k14h14 14 14 28886 77312 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 28886) < 77312)

private theorem chainL575k14h14_16 : ChainAt false policyL575k14h14 14 14 71335 0 1000000 :=
  ChainAt.split (mid:=77312) (ChainAt.cons partL575k14h14_17 (ChainAt.cons partL575k14h14_18 (ChainAt.cons partL575k14h14_19 (ChainAt.cons partL575k14h14_20 (ChainAt.cons partL575k14h14_21 (ChainAt.cons partL575k14h14_22 (ChainAt.cons partL575k14h14_23 (ChainAt.cons partL575k14h14_24 (ChainAt.cons partL575k14h14_25 (ChainAt.cons partL575k14h14_26 (chainL575k14h14_27))))))))))) (ChainAt.cons partL575k14h14_137 (ChainAt.cons partL575k14h14_138 (ChainAt.cons partL575k14h14_139 (ChainAt.cons partL575k14h14_140 (ChainAt.cons partL575k14h14_141 (ChainAt.cons partL575k14h14_142 (ChainAt.cons partL575k14h14_143 (chainL575k14h14_144))))))))

private theorem chainL575k14h14_13 : ChainAt false policyL575k14h14 14 14 72224 0 1000000 :=
  ChainAt.cons partL575k14h14_13 (ChainAt.cons partL575k14h14_14 (ChainAt.cons partL575k14h14_15 (chainL575k14h14_16)))

private theorem coverL575k14h14 : Covers false policyL575k14h14 14 14 :=
  ChainAt.cons partL575k14h14_0 (ChainAt.cons partL575k14h14_1 (ChainAt.cons partL575k14h14_2 (ChainAt.cons partL575k14h14_3 (ChainAt.cons partL575k14h14_4 (ChainAt.cons partL575k14h14_5 (ChainAt.cons partL575k14h14_6 (ChainAt.cons partL575k14h14_7 (ChainAt.cons partL575k14h14_8 (ChainAt.cons partL575k14h14_9 (ChainAt.cons partL575k14h14_10 (ChainAt.cons partL575k14h14_11 (ChainAt.cons partL575k14h14_12 (chainL575k14h14_13)))))))))))))

theorem rangeL575k14h14 : Section 575 631 14 14 :=
  section_of (p:=9497) (u:=97557) (P:=30621) coverL575k14h14 tollL575k14h14 gainL575k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
