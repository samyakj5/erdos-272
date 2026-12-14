module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k14h14 : Mid.Policy := ⟨575, 631, 28, 14, 10140, 97211, false⟩

private theorem gainextraS575k14h14 : WorstPoint.Gram.checkGain true 14 33499 575 57 = true := by
  decide +kernel

private theorem tollextraS575k14h14 : WorstPoint.crestToll policyextraS575k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k14h14_0 : entry true policyextraS575k14h14 14 14 254000 158103 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_1 : entry true policyextraS575k14h14 14 14 158103 133864 3 1594489 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_2 : entry true policyextraS575k14h14 14 14 133864 121367 3 1467499 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_3 : entry true policyextraS575k14h14 14 14 121367 107836 3 1397513 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_4 : entry true policyextraS575k14h14 14 14 107836 97168 3 1317537 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_5 : entry true policyextraS575k14h14 14 14 97168 88451 4 1250873 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_6 : entry true policyextraS575k14h14 14 14 88451 81312 4 1193631 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_7 : entry true policyextraS575k14h14 14 14 81312 75782 4 1144613 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_8 : entry true policyextraS575k14h14 14 14 75782 71283 4 1105143 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_9 : entry true policyextraS575k14h14 14 14 71283 67791 4 1071957 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_10 : entry true policyextraS575k14h14 14 14 67791 64952 4 1045471 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_11 : entry true policyextraS575k14h14 14 14 64952 62696 4 1023429 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_12 : entry true policyextraS575k14h14 14 14 62696 60908 4 1005569 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_13 : entry true policyextraS575k14h14 14 14 60908 59523 4 991183 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_14 : entry true policyextraS575k14h14 14 14 59523 58384 4 979895 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_15 : entry true policyextraS575k14h14 14 14 58384 57429 4 970513 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_16 : entry true policyextraS575k14h14 14 14 57429 56616 4 962575 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_17 : entry true policyextraS575k14h14 14 14 56616 56031 4 955767 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_18 : entry true policyextraS575k14h14 14 14 56031 55541 4 950837 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_19 : entry true policyextraS575k14h14 14 14 55541 55210 4 946687 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_20 : entry true policyextraS575k14h14 14 14 55210 54967 4 943875 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_22 : entry true policyextraS575k14h14 14 14 54967 50788 4 941803 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_23 : entry true policyextraS575k14h14 14 14 50788 48038 4 905449 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_24 : entry true policyextraS575k14h14 14 14 48038 46057 4 880705 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_25 : entry true policyextraS575k14h14 14 14 46057 44820 4 862437 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_26 : entry true policyextraS575k14h14 14 14 44820 43920 4 850831 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_27 : entry true policyextraS575k14h14 14 14 43920 43280 4 842285 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_28 : entry true policyextraS575k14h14 14 14 43280 42886 4 836155 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_29 : entry true policyextraS575k14h14 14 14 42886 42655 4 832359 0 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_31 : entry true policyextraS575k14h14 14 14 42655 40442 4 830125 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_32 : entry true policyextraS575k14h14 14 14 40442 38868 4 808409 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_33 : entry true policyextraS575k14h14 14 14 38868 37760 4 792601 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_34 : entry true policyextraS575k14h14 14 14 37760 36994 4 781279 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_35 : entry true policyextraS575k14h14 14 14 36994 36524 4 773355 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_36 : entry true policyextraS575k14h14 14 14 36524 36069 4 768453 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_37 : entry true policyextraS575k14h14 14 14 36069 35760 4 763675 0 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_39 : entry true policyextraS575k14h14 14 14 35760 34500 4 760415 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_40 : entry true policyextraS575k14h14 14 14 34500 33629 4 746969 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_41 : entry true policyextraS575k14h14 14 14 33629 32990 4 737531 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_42 : entry true policyextraS575k14h14 14 14 32990 32591 4 730527 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_43 : entry true policyextraS575k14h14 14 14 32591 32326 4 726121 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_44 : entry true policyextraS575k14h14 14 14 32326 32091 4 723179 0 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_46 : entry true policyextraS575k14h14 14 14 32091 31407 4 720561 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_47 : entry true policyextraS575k14h14 14 14 31407 30818 5 712883 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_48 : entry true policyextraS575k14h14 14 14 30818 30183 4 957919664122 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_49 : entry true policyextraS575k14h14 14 14 30183 28795 4 960895659826 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_50 : entry true policyextraS575k14h14 14 14 28795 25807 4 967417650180 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_51 : entry true policyextraS575k14h14 14 14 25807 19442 4 981543628126 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_52 : entry true policyextraS575k14h14 14 14 19442 5165 3 1061811623550 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_53 : entry true policyextraS575k14h14 14 14 5165 0 2 291472 0 7296 = true := by
  decide +kernel

private theorem partextraS575k14h14_54 : entry true policyextraS575k14h14 14 14 32091 31264 5 693353 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_55 : entry true policyextraS575k14h14 14 14 31264 30452 5 683477 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_56 : entry true policyextraS575k14h14 14 14 30452 29163 4 930741604372 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_57 : entry true policyextraS575k14h14 14 14 29163 26387 4 936759594454 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_58 : entry true policyextraS575k14h14 14 14 26387 20467 4 949793571740 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_59 : entry true policyextraS575k14h14 14 14 20467 7116 3 1027251564800 7296 14593 = true := by
  decide +kernel

private theorem partextraS575k14h14_60 : entry true policyextraS575k14h14 14 14 7116 0 2 254604 7296 14593 = true := by
  decide +kernel

private theorem chainextraS575k14h14_45 : ChainAt true policyextraS575k14h14 14 14 32091 0 14593 :=
  ChainAt.split (mid:=7296) (ChainAt.cons partextraS575k14h14_46 (ChainAt.cons partextraS575k14h14_47 (ChainAt.cons partextraS575k14h14_48 (ChainAt.cons partextraS575k14h14_49 (ChainAt.cons partextraS575k14h14_50 (ChainAt.cons partextraS575k14h14_51 (ChainAt.cons partextraS575k14h14_52 (ChainAt.endAt partextraS575k14h14_53)))))))) (ChainAt.cons partextraS575k14h14_54 (ChainAt.cons partextraS575k14h14_55 (ChainAt.cons partextraS575k14h14_56 (ChainAt.cons partextraS575k14h14_57 (ChainAt.cons partextraS575k14h14_58 (ChainAt.cons partextraS575k14h14_59 (ChainAt.endAt partextraS575k14h14_60)))))))

private theorem chainextraS575k14h14_41 : ChainAt true policyextraS575k14h14 14 14 33629 0 14593 :=
  ChainAt.cons partextraS575k14h14_41 (ChainAt.cons partextraS575k14h14_42 (ChainAt.cons partextraS575k14h14_43 (ChainAt.cons partextraS575k14h14_44 (chainextraS575k14h14_45))))

private theorem partextraS575k14h14_61 : entry true policyextraS575k14h14 14 14 35760 34426 4 708663 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_62 : entry true policyextraS575k14h14 14 14 34426 33476 4 692675 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_63 : entry true policyextraS575k14h14 14 14 33476 32748 4 681049 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_64 : entry true policyextraS575k14h14 14 14 32748 32267 4 671997 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_65 : entry true policyextraS575k14h14 14 14 32267 31834 5 665943 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_66 : entry true policyextraS575k14h14 14 14 31834 31404 5 660445 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_67 : entry true policyextraS575k14h14 14 14 31404 30957 5 654937 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_68 : entry true policyextraS575k14h14 14 14 30957 30547 5 649159 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_69 : entry true policyextraS575k14h14 14 14 30547 30132 5 643811 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_70 : entry true policyextraS575k14h14 14 14 30132 29681 5 638349 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_71 : entry true policyextraS575k14h14 14 14 29681 29278 5 632357 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_72 : entry true policyextraS575k14h14 14 14 29278 28819 4 907415534366 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_73 : entry true policyextraS575k14h14 14 14 28819 27818 4 909551530284 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_74 : entry true policyextraS575k14h14 14 14 27818 25730 4 914217521158 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_75 : entry true policyextraS575k14h14 14 14 25730 21226 4 923993501042 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_76 : entry true policyextraS575k14h14 14 14 21226 11545 4 945275451456 14593 29187 = true := by
  decide +kernel

private theorem partextraS575k14h14_77 : entry true policyextraS575k14h14 14 14 11545 0 2 295538 14593 29187 = true := by
  decide +kernel

private theorem chainextraS575k14h14_63 : ChainAt true policyextraS575k14h14 14 14 33476 14593 29187 :=
  ChainAt.cons partextraS575k14h14_63 (ChainAt.cons partextraS575k14h14_64 (ChainAt.cons partextraS575k14h14_65 (ChainAt.cons partextraS575k14h14_66 (ChainAt.cons partextraS575k14h14_67 (ChainAt.cons partextraS575k14h14_68 (ChainAt.cons partextraS575k14h14_69 (ChainAt.cons partextraS575k14h14_70 (ChainAt.cons partextraS575k14h14_71 (ChainAt.cons partextraS575k14h14_72 (ChainAt.cons partextraS575k14h14_73 (ChainAt.cons partextraS575k14h14_74 (ChainAt.cons partextraS575k14h14_75 (ChainAt.cons partextraS575k14h14_76 (ChainAt.endAt partextraS575k14h14_77))))))))))))))

private theorem chainextraS575k14h14_38 : ChainAt true policyextraS575k14h14 14 14 35760 0 29187 :=
  ChainAt.split (mid:=14593) (ChainAt.cons partextraS575k14h14_39 (ChainAt.cons partextraS575k14h14_40 (chainextraS575k14h14_41))) (ChainAt.cons partextraS575k14h14_61 (ChainAt.cons partextraS575k14h14_62 (chainextraS575k14h14_63)))

private theorem partextraS575k14h14_78 : entry true policyextraS575k14h14 14 14 42655 40382 4 734977 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_79 : entry true policyextraS575k14h14 14 14 40382 38642 4 707375 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_80 : entry true policyextraS575k14h14 14 14 38642 37376 4 685419 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_81 : entry true policyextraS575k14h14 14 14 37376 36451 4 668947 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_82 : entry true policyextraS575k14h14 14 14 36451 35622 4 656621 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_83 : entry true policyextraS575k14h14 14 14 35622 35003 4 645355 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_84 : entry true policyextraS575k14h14 14 14 35003 34561 4 636797 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_85 : entry true policyextraS575k14h14 14 14 34561 34230 4 630607 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_86 : entry true policyextraS575k14h14 14 14 34230 33931 4 625929 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_87 : entry true policyextraS575k14h14 14 14 33931 33710 4 621667 29187 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_89 : entry true policyextraS575k14h14 14 14 33710 32314 5 618497 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_90 : entry true policyextraS575k14h14 14 14 32314 30843 5 598039 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_91 : entry true policyextraS575k14h14 14 14 30843 29338 5 575601 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_92 : entry true policyextraS575k14h14 14 14 29338 27795 5 551579 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_93 : entry true policyextraS575k14h14 14 14 27795 24874 4 856993382650 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_94 : entry true policyextraS575k14h14 14 14 24874 18188 4 472126 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_95 : entry true policyextraS575k14h14 14 14 18188 0 3 309194 29187 43781 = true := by
  decide +kernel

private theorem partextraS575k14h14_96 : entry true policyextraS575k14h14 14 14 33710 30643 5 535161 43781 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_97 : entry true policyextraS575k14h14 14 14 30643 26985 5 475891 43781 58375 = true := by
  decide +kernel

private theorem partextraS575k14h14_98 : entry true policyextraS575k14h14 14 14 26985 19974 4 390192 43781 58375 = true := by
  decide +kernel

private theorem chainextraS575k14h14_99 : ChainAt true policyextraS575k14h14 14 14 19974 43781 58375 :=
  ChainAt.close (by decide +kernel : min 58375 (Maple.exteriorCost 19974) < 43781)

private theorem chainextraS575k14h14_88 : ChainAt true policyextraS575k14h14 14 14 33710 29187 58375 :=
  ChainAt.split (mid:=43781) (ChainAt.cons partextraS575k14h14_89 (ChainAt.cons partextraS575k14h14_90 (ChainAt.cons partextraS575k14h14_91 (ChainAt.cons partextraS575k14h14_92 (ChainAt.cons partextraS575k14h14_93 (ChainAt.cons partextraS575k14h14_94 (ChainAt.endAt partextraS575k14h14_95))))))) (ChainAt.cons partextraS575k14h14_96 (ChainAt.cons partextraS575k14h14_97 (ChainAt.cons partextraS575k14h14_98 (chainextraS575k14h14_99))))

private theorem chainextraS575k14h14_30 : ChainAt true policyextraS575k14h14 14 14 42655 0 58375 :=
  ChainAt.split (mid:=29187) (ChainAt.cons partextraS575k14h14_31 (ChainAt.cons partextraS575k14h14_32 (ChainAt.cons partextraS575k14h14_33 (ChainAt.cons partextraS575k14h14_34 (ChainAt.cons partextraS575k14h14_35 (ChainAt.cons partextraS575k14h14_36 (ChainAt.cons partextraS575k14h14_37 (chainextraS575k14h14_38)))))))) (ChainAt.cons partextraS575k14h14_78 (ChainAt.cons partextraS575k14h14_79 (ChainAt.cons partextraS575k14h14_80 (ChainAt.cons partextraS575k14h14_81 (ChainAt.cons partextraS575k14h14_82 (ChainAt.cons partextraS575k14h14_83 (ChainAt.cons partextraS575k14h14_84 (ChainAt.cons partextraS575k14h14_85 (ChainAt.cons partextraS575k14h14_86 (ChainAt.cons partextraS575k14h14_87 (chainextraS575k14h14_88)))))))))))

private theorem chainextraS575k14h14_27 : ChainAt true policyextraS575k14h14 14 14 43920 0 58375 :=
  ChainAt.cons partextraS575k14h14_27 (ChainAt.cons partextraS575k14h14_28 (ChainAt.cons partextraS575k14h14_29 (chainextraS575k14h14_30)))

private theorem partextraS575k14h14_100 : entry true policyextraS575k14h14 14 14 54967 50624 4 773517 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_101 : entry true policyextraS575k14h14 14 14 50624 46650 4 717925 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_102 : entry true policyextraS575k14h14 14 14 46650 42865 4 662075 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_103 : entry true policyextraS575k14h14 14 14 42865 39186 4 602905 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_104 : entry true policyextraS575k14h14 14 14 39186 35258 5 537413 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_105 : entry true policyextraS575k14h14 14 14 35258 29514 5 453557 58375 1000000 = true := by
  decide +kernel

private theorem partextraS575k14h14_106 : entry true policyextraS575k14h14 14 14 29514 19755 5 258063 58375 1000000 = true := by
  decide +kernel

private theorem chainextraS575k14h14_107 : ChainAt true policyextraS575k14h14 14 14 19755 58375 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19755) < 58375)

private theorem chainextraS575k14h14_105 : ChainAt true policyextraS575k14h14 14 14 35258 58375 1000000 :=
  ChainAt.cons partextraS575k14h14_105 (ChainAt.cons partextraS575k14h14_106 (chainextraS575k14h14_107))

private theorem chainextraS575k14h14_21 : ChainAt true policyextraS575k14h14 14 14 54967 0 1000000 :=
  ChainAt.split (mid:=58375) (ChainAt.cons partextraS575k14h14_22 (ChainAt.cons partextraS575k14h14_23 (ChainAt.cons partextraS575k14h14_24 (ChainAt.cons partextraS575k14h14_25 (ChainAt.cons partextraS575k14h14_26 (chainextraS575k14h14_27)))))) (ChainAt.cons partextraS575k14h14_100 (ChainAt.cons partextraS575k14h14_101 (ChainAt.cons partextraS575k14h14_102 (ChainAt.cons partextraS575k14h14_103 (ChainAt.cons partextraS575k14h14_104 (chainextraS575k14h14_105))))))

private theorem chainextraS575k14h14_13 : ChainAt true policyextraS575k14h14 14 14 60908 0 1000000 :=
  ChainAt.cons partextraS575k14h14_13 (ChainAt.cons partextraS575k14h14_14 (ChainAt.cons partextraS575k14h14_15 (ChainAt.cons partextraS575k14h14_16 (ChainAt.cons partextraS575k14h14_17 (ChainAt.cons partextraS575k14h14_18 (ChainAt.cons partextraS575k14h14_19 (ChainAt.cons partextraS575k14h14_20 (chainextraS575k14h14_21))))))))

private theorem coverextraS575k14h14 : Covers true policyextraS575k14h14 14 14 :=
  ChainAt.cons partextraS575k14h14_0 (ChainAt.cons partextraS575k14h14_1 (ChainAt.cons partextraS575k14h14_2 (ChainAt.cons partextraS575k14h14_3 (ChainAt.cons partextraS575k14h14_4 (ChainAt.cons partextraS575k14h14_5 (ChainAt.cons partextraS575k14h14_6 (ChainAt.cons partextraS575k14h14_7 (ChainAt.cons partextraS575k14h14_8 (ChainAt.cons partextraS575k14h14_9 (ChainAt.cons partextraS575k14h14_10 (ChainAt.cons partextraS575k14h14_11 (ChainAt.cons partextraS575k14h14_12 (chainextraS575k14h14_13)))))))))))))

theorem rangeextraS575k14h14 : Section true 575 631 14 14 :=
  section_of (k:=14) (H:=14) (N:=575) (M:=631) (p:=10140) (u:=97211) (P:=33499) coverextraS575k14h14 tollextraS575k14h14 gainextraS575k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
