module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k17h17 : Mid.Policy := ⟨575, 603, 29, 17, 10765, 101245, false⟩

private theorem gainextraS575k17h17 : WorstPoint.Gram.checkGain true 17 41973 575 29 = true := by
  decide +kernel

private theorem tollextraS575k17h17 : WorstPoint.crestToll policyextraS575k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k17h17_0 : entry true policyextraS575k17h17 17 17 254000 167247 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_1 : entry true policyextraS575k17h17 17 17 167247 149987 4 1639835 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_2 : entry true policyextraS575k17h17 17 17 149987 141443 4 1553129 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_3 : entry true policyextraS575k17h17 17 17 141443 137066 4 1508359 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_4 : entry true policyextraS575k17h17 17 17 137066 134850 4 1484899 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_5 : entry true policyextraS575k17h17 17 17 134850 133719 4 1472879 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_6 : entry true policyextraS575k17h17 17 17 133719 133058 4 1466707 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_7 : entry true policyextraS575k17h17 17 17 133058 132719 4 1463087 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_9 : entry true policyextraS575k17h17 17 17 132719 121904 4 1461227 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_10 : entry true policyextraS575k17h17 17 17 121904 113663 4 1400593 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_11 : entry true policyextraS575k17h17 17 17 113663 106353 5 1352559 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_12 : entry true policyextraS575k17h17 17 17 106353 101736 5 1308475 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_13 : entry true policyextraS575k17h17 17 17 101736 98644 5 1279845 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_14 : entry true policyextraS575k17h17 17 17 98644 96764 5 1260307 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_15 : entry true policyextraS575k17h17 17 17 96764 95611 5 1248279 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_16 : entry true policyextraS575k17h17 17 17 95611 94995 5 1240843 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_17 : entry true policyextraS575k17h17 17 17 94995 94612 5 1236853 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_18 : entry true policyextraS575k17h17 17 17 94612 94113 5 1234365 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_19 : entry true policyextraS575k17h17 17 17 94113 93864 5 1231115 0 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_21 : entry true policyextraS575k17h17 17 17 93864 89181 5 1229491 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_22 : entry true policyextraS575k17h17 17 17 89181 86467 5 1198529 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_23 : entry true policyextraS575k17h17 17 17 86467 84763 5 1180213 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_24 : entry true policyextraS575k17h17 17 17 84763 83864 5 1168565 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_25 : entry true policyextraS575k17h17 17 17 83864 83296 5 1162373 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_26 : entry true policyextraS575k17h17 17 17 83296 82936 5 1158443 0 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_28 : entry true policyextraS575k17h17 17 17 82936 80218 5 1155947 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_29 : entry true policyextraS575k17h17 17 17 80218 76576 4 730119867030 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_30 : entry true policyextraS575k17h17 17 17 76576 71643 4 745223856118 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_31 : entry true policyextraS575k17h17 17 17 71643 64962 4 765873840522 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_32 : entry true policyextraS575k17h17 17 17 64962 55897 4 794203817708 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_33 : entry true policyextraS575k17h17 17 17 55897 43611 4 833341783042 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_34 : entry true policyextraS575k17h17 17 17 43611 26933 4 887761727090 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_35 : entry true policyextraS575k17h17 17 17 26933 0 4 660452 0 39384 = true := by
  decide +kernel

private theorem partextraS575k17h17_36 : entry true policyextraS575k17h17 17 17 82936 80960 5 1091783 39384 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_37 : entry true policyextraS575k17h17 17 17 80960 79740 5 1075993 39384 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_38 : entry true policyextraS575k17h17 17 17 79740 79001 5 1066117 39384 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_39 : entry true policyextraS575k17h17 17 17 79001 78581 5 1060087 39384 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_40 : entry true policyextraS575k17h17 17 17 78581 78347 5 1056643 39384 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_42 : entry true policyextraS575k17h17 17 17 78347 73971 4 588861643578 39384 59076 = true := by
  decide +kernel

private theorem partextraS575k17h17_43 : entry true policyextraS575k17h17 17 17 73971 67986 4 606687624692 39384 59076 = true := by
  decide +kernel

private theorem partextraS575k17h17_44 : entry true policyextraS575k17h17 17 17 67986 59844 4 631333596658 39384 59076 = true := by
  decide +kernel

private theorem partextraS575k17h17_45 : entry true policyextraS575k17h17 17 17 59844 48654 4 665377553524 39384 59076 = true := by
  decide +kernel

private theorem partextraS575k17h17_46 : entry true policyextraS575k17h17 17 17 48654 33123 4 713189481228 39384 59076 = true := by
  decide +kernel

private theorem partextraS575k17h17_47 : entry true policyextraS575k17h17 17 17 33123 9519 4 552982 39384 59076 = true := by
  decide +kernel

private theorem chainextraS575k17h17_48 : ChainAt true policyextraS575k17h17 17 17 9519 39384 59076 :=
  ChainAt.close (by decide +kernel : min 59076 (Maple.exteriorCost 9519) < 39384)

private theorem partextraS575k17h17_49 : entry true policyextraS575k17h17 17 17 78347 76319 4 515369529094 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_50 : entry true policyextraS575k17h17 17 17 76319 73545 4 523523518862 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_51 : entry true policyextraS575k17h17 17 17 73545 69797 4 534731504274 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_52 : entry true policyextraS575k17h17 17 17 69797 64770 4 549977483366 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_53 : entry true policyextraS575k17h17 17 17 64770 57915 4 570613452812 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_54 : entry true policyextraS575k17h17 17 17 57915 48523 4 599111405362 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_55 : entry true policyextraS575k17h17 17 17 48523 35406 4 638863324682 59076 78768 = true := by
  decide +kernel

private theorem partextraS575k17h17_56 : entry true policyextraS575k17h17 17 17 35406 13024 4 450556 59076 78768 = true := by
  decide +kernel

private theorem chainextraS575k17h17_57 : ChainAt true policyextraS575k17h17 17 17 13024 59076 78768 :=
  ChainAt.close (by decide +kernel : min 78768 (Maple.exteriorCost 13024) < 59076)

private theorem chainextraS575k17h17_56 : ChainAt true policyextraS575k17h17 17 17 35406 59076 78768 :=
  ChainAt.cons partextraS575k17h17_56 (chainextraS575k17h17_57)

private theorem chainextraS575k17h17_41 : ChainAt true policyextraS575k17h17 17 17 78347 39384 78768 :=
  ChainAt.split (mid:=59076) (ChainAt.cons partextraS575k17h17_42 (ChainAt.cons partextraS575k17h17_43 (ChainAt.cons partextraS575k17h17_44 (ChainAt.cons partextraS575k17h17_45 (ChainAt.cons partextraS575k17h17_46 (ChainAt.cons partextraS575k17h17_47 (chainextraS575k17h17_48))))))) (ChainAt.cons partextraS575k17h17_49 (ChainAt.cons partextraS575k17h17_50 (ChainAt.cons partextraS575k17h17_51 (ChainAt.cons partextraS575k17h17_52 (ChainAt.cons partextraS575k17h17_53 (ChainAt.cons partextraS575k17h17_54 (ChainAt.cons partextraS575k17h17_55 (chainextraS575k17h17_56))))))))

private theorem chainextraS575k17h17_27 : ChainAt true policyextraS575k17h17 17 17 82936 0 78768 :=
  ChainAt.split (mid:=39384) (ChainAt.cons partextraS575k17h17_28 (ChainAt.cons partextraS575k17h17_29 (ChainAt.cons partextraS575k17h17_30 (ChainAt.cons partextraS575k17h17_31 (ChainAt.cons partextraS575k17h17_32 (ChainAt.cons partextraS575k17h17_33 (ChainAt.cons partextraS575k17h17_34 (ChainAt.endAt partextraS575k17h17_35)))))))) (ChainAt.cons partextraS575k17h17_36 (ChainAt.cons partextraS575k17h17_37 (ChainAt.cons partextraS575k17h17_38 (ChainAt.cons partextraS575k17h17_39 (ChainAt.cons partextraS575k17h17_40 (chainextraS575k17h17_41))))))

private theorem partextraS575k17h17_58 : entry true policyextraS575k17h17 17 17 93864 90469 5 1108373 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_59 : entry true policyextraS575k17h17 17 17 90469 88255 5 1079241 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_60 : entry true policyextraS575k17h17 17 17 88255 86826 5 1059733 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_61 : entry true policyextraS575k17h17 17 17 86826 85906 5 1046913 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_62 : entry true policyextraS575k17h17 17 17 85906 85329 5 1038561 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_63 : entry true policyextraS575k17h17 17 17 85329 84985 5 1033281 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_64 : entry true policyextraS575k17h17 17 17 84985 84757 5 1030119 78768 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_66 : entry true policyextraS575k17h17 17 17 84757 82313 5 1028017 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_67 : entry true policyextraS575k17h17 17 17 82313 80652 5 1005151 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_68 : entry true policyextraS575k17h17 17 17 80652 79561 5 989249 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_69 : entry true policyextraS575k17h17 17 17 79561 78882 5 978637 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_70 : entry true policyextraS575k17h17 17 17 78882 78434 5 971961 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_71 : entry true policyextraS575k17h17 17 17 78434 78159 5 967527 78768 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_73 : entry true policyextraS575k17h17 17 17 78159 76609 5 964793 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_74 : entry true policyextraS575k17h17 17 17 76609 75507 5 949203 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_75 : entry true policyextraS575k17h17 17 17 75507 74637 4 453839391768 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_76 : entry true policyextraS575k17h17 17 17 74637 73450 4 457317386228 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_77 : entry true policyextraS575k17h17 17 17 73450 71834 4 462073378508 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_78 : entry true policyextraS575k17h17 17 17 71834 69703 4 468565367676 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_79 : entry true policyextraS575k17h17 17 17 69703 66825 4 477159352782 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_80 : entry true policyextraS575k17h17 17 17 66825 62905 4 488823331442 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_81 : entry true policyextraS575k17h17 17 17 62905 57623 4 504825299728 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_82 : entry true policyextraS575k17h17 17 17 57623 50248 4 526597250842 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_83 : entry true policyextraS575k17h17 17 17 50248 39625 4 607230 78768 98460 = true := by
  decide +kernel

private theorem partextraS575k17h17_84 : entry true policyextraS575k17h17 17 17 39625 17225 4 602698933568 78768 98460 = true := by
  decide +kernel

private theorem chainextraS575k17h17_85 : ChainAt true policyextraS575k17h17 17 17 17225 78768 98460 :=
  ChainAt.close (by decide +kernel : min 98460 (Maple.exteriorCost 17225) < 78768)

private theorem chainextraS575k17h17_78 : ChainAt true policyextraS575k17h17 17 17 71834 78768 98460 :=
  ChainAt.cons partextraS575k17h17_78 (ChainAt.cons partextraS575k17h17_79 (ChainAt.cons partextraS575k17h17_80 (ChainAt.cons partextraS575k17h17_81 (ChainAt.cons partextraS575k17h17_82 (ChainAt.cons partextraS575k17h17_83 (ChainAt.cons partextraS575k17h17_84 (chainextraS575k17h17_85)))))))

private theorem partextraS575k17h17_86 : entry true policyextraS575k17h17 17 17 78159 76149 5 909189 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_87 : entry true policyextraS575k17h17 17 17 76149 74656 5 886109 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_88 : entry true policyextraS575k17h17 17 17 74656 73592 5 868449 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_89 : entry true policyextraS575k17h17 17 17 73592 72836 5 855575 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_90 : entry true policyextraS575k17h17 17 17 72836 72299 5 846269 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_91 : entry true policyextraS575k17h17 17 17 72299 71897 5 839579 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_92 : entry true policyextraS575k17h17 17 17 71897 71613 5 353407187928 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_93 : entry true policyextraS575k17h17 17 17 71613 71200 5 354515185440 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_94 : entry true policyextraS575k17h17 17 17 71200 70662 5 356127181784 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_95 : entry true policyextraS575k17h17 17 17 70662 69946 5 358229176960 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_96 : entry true policyextraS575k17h17 17 17 69946 68959 5 361031170420 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_97 : entry true policyextraS575k17h17 17 17 68959 67483 5 364899161168 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_98 : entry true policyextraS575k17h17 17 17 67483 65434 5 370699146794 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_99 : entry true policyextraS575k17h17 17 17 65434 62616 5 378777125628 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_100 : entry true policyextraS575k17h17 17 17 62616 58549 5 389937093802 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_101 : entry true policyextraS575k17h17 17 17 58549 52510 5 406157040530 98460 118152 = true := by
  decide +kernel

private theorem partextraS575k17h17_102 : entry true policyextraS575k17h17 17 17 52510 41010 5 430484933494 98460 118152 = true := by
  decide +kernel

private theorem chainextraS575k17h17_103 : ChainAt true policyextraS575k17h17 17 17 41010 98460 118152 :=
  ChainAt.close (by decide +kernel : min 118152 (Maple.exteriorCost 41010) < 98460)

private theorem chainextraS575k17h17_91 : ChainAt true policyextraS575k17h17 17 17 72299 98460 118152 :=
  ChainAt.cons partextraS575k17h17_91 (ChainAt.cons partextraS575k17h17_92 (ChainAt.cons partextraS575k17h17_93 (ChainAt.cons partextraS575k17h17_94 (ChainAt.cons partextraS575k17h17_95 (ChainAt.cons partextraS575k17h17_96 (ChainAt.cons partextraS575k17h17_97 (ChainAt.cons partextraS575k17h17_98 (ChainAt.cons partextraS575k17h17_99 (ChainAt.cons partextraS575k17h17_100 (ChainAt.cons partextraS575k17h17_101 (ChainAt.cons partextraS575k17h17_102 (chainextraS575k17h17_103))))))))))))

private theorem chainextraS575k17h17_72 : ChainAt true policyextraS575k17h17 17 17 78159 78768 118152 :=
  ChainAt.split (mid:=98460) (ChainAt.cons partextraS575k17h17_73 (ChainAt.cons partextraS575k17h17_74 (ChainAt.cons partextraS575k17h17_75 (ChainAt.cons partextraS575k17h17_76 (ChainAt.cons partextraS575k17h17_77 (chainextraS575k17h17_78)))))) (ChainAt.cons partextraS575k17h17_86 (ChainAt.cons partextraS575k17h17_87 (ChainAt.cons partextraS575k17h17_88 (ChainAt.cons partextraS575k17h17_89 (ChainAt.cons partextraS575k17h17_90 (chainextraS575k17h17_91))))))

private theorem partextraS575k17h17_104 : entry true policyextraS575k17h17 17 17 84757 81515 5 923487 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_105 : entry true policyextraS575k17h17 17 17 81515 79059 5 884405 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_106 : entry true policyextraS575k17h17 17 17 79059 77185 5 853141 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_107 : entry true policyextraS575k17h17 17 17 77185 75730 5 828169 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_108 : entry true policyextraS575k17h17 17 17 75730 74641 5 808023 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_109 : entry true policyextraS575k17h17 17 17 74641 73611 5 792465 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_110 : entry true policyextraS575k17h17 17 17 73611 72757 5 777335 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_111 : entry true policyextraS575k17h17 17 17 72757 72135 5 764459 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_112 : entry true policyextraS575k17h17 17 17 72135 71540 5 754877 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_113 : entry true policyextraS575k17h17 17 17 71540 70971 5 745543 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_114 : entry true policyextraS575k17h17 17 17 70971 70448 5 736451 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_115 : entry true policyextraS575k17h17 17 17 70448 69932 5 727945 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_116 : entry true policyextraS575k17h17 17 17 69932 69399 5 719405 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_117 : entry true policyextraS575k17h17 17 17 69399 68784 5 710421 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_118 : entry true policyextraS575k17h17 17 17 68784 68118 5 699835 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_119 : entry true policyextraS575k17h17 17 17 68118 67465 5 688091 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_120 : entry true policyextraS575k17h17 17 17 67465 66725 5 676269 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_121 : entry true policyextraS575k17h17 17 17 66725 65939 5 662471 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_122 : entry true policyextraS575k17h17 17 17 65939 64498 5 647304 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_123 : entry true policyextraS575k17h17 17 17 64498 61454 5 310752928670 118152 157537 = true := by
  decide +kernel

private theorem partextraS575k17h17_124 : entry true policyextraS575k17h17 17 17 61454 54659 5 322720869436 118152 157537 = true := by
  decide +kernel

private theorem chainextraS575k17h17_125 : ChainAt true policyextraS575k17h17 17 17 54659 118152 157537 :=
  ChainAt.close (by decide +kernel : min 157537 (Maple.exteriorCost 54659) < 118152)

private theorem chainextraS575k17h17_116 : ChainAt true policyextraS575k17h17 17 17 69932 118152 157537 :=
  ChainAt.cons partextraS575k17h17_116 (ChainAt.cons partextraS575k17h17_117 (ChainAt.cons partextraS575k17h17_118 (ChainAt.cons partextraS575k17h17_119 (ChainAt.cons partextraS575k17h17_120 (ChainAt.cons partextraS575k17h17_121 (ChainAt.cons partextraS575k17h17_122 (ChainAt.cons partextraS575k17h17_123 (ChainAt.cons partextraS575k17h17_124 (chainextraS575k17h17_125)))))))))

private theorem chainextraS575k17h17_65 : ChainAt true policyextraS575k17h17 17 17 84757 78768 157537 :=
  ChainAt.split (mid:=118152) (ChainAt.cons partextraS575k17h17_66 (ChainAt.cons partextraS575k17h17_67 (ChainAt.cons partextraS575k17h17_68 (ChainAt.cons partextraS575k17h17_69 (ChainAt.cons partextraS575k17h17_70 (ChainAt.cons partextraS575k17h17_71 (chainextraS575k17h17_72))))))) (ChainAt.cons partextraS575k17h17_104 (ChainAt.cons partextraS575k17h17_105 (ChainAt.cons partextraS575k17h17_106 (ChainAt.cons partextraS575k17h17_107 (ChainAt.cons partextraS575k17h17_108 (ChainAt.cons partextraS575k17h17_109 (ChainAt.cons partextraS575k17h17_110 (ChainAt.cons partextraS575k17h17_111 (ChainAt.cons partextraS575k17h17_112 (ChainAt.cons partextraS575k17h17_113 (ChainAt.cons partextraS575k17h17_114 (ChainAt.cons partextraS575k17h17_115 (chainextraS575k17h17_116)))))))))))))

private theorem chainextraS575k17h17_64 : ChainAt true policyextraS575k17h17 17 17 84985 78768 157537 :=
  ChainAt.cons partextraS575k17h17_64 (chainextraS575k17h17_65)

private theorem chainextraS575k17h17_20 : ChainAt true policyextraS575k17h17 17 17 93864 0 157537 :=
  ChainAt.split (mid:=78768) (ChainAt.cons partextraS575k17h17_21 (ChainAt.cons partextraS575k17h17_22 (ChainAt.cons partextraS575k17h17_23 (ChainAt.cons partextraS575k17h17_24 (ChainAt.cons partextraS575k17h17_25 (ChainAt.cons partextraS575k17h17_26 (chainextraS575k17h17_27))))))) (ChainAt.cons partextraS575k17h17_58 (ChainAt.cons partextraS575k17h17_59 (ChainAt.cons partextraS575k17h17_60 (ChainAt.cons partextraS575k17h17_61 (ChainAt.cons partextraS575k17h17_62 (ChainAt.cons partextraS575k17h17_63 (chainextraS575k17h17_64)))))))

private theorem chainextraS575k17h17_13 : ChainAt true policyextraS575k17h17 17 17 101736 0 157537 :=
  ChainAt.cons partextraS575k17h17_13 (ChainAt.cons partextraS575k17h17_14 (ChainAt.cons partextraS575k17h17_15 (ChainAt.cons partextraS575k17h17_16 (ChainAt.cons partextraS575k17h17_17 (ChainAt.cons partextraS575k17h17_18 (ChainAt.cons partextraS575k17h17_19 (chainextraS575k17h17_20)))))))

private theorem partextraS575k17h17_126 : entry true policyextraS575k17h17 17 17 132719 120577 4 1300137 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_127 : entry true policyextraS575k17h17 17 17 120577 111011 5 1195551 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_128 : entry true policyextraS575k17h17 17 17 111011 102649 5 1103393 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_129 : entry true policyextraS575k17h17 17 17 102649 95195 5 1012877 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_130 : entry true policyextraS575k17h17 17 17 95195 88328 5 920819 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_131 : entry true policyextraS575k17h17 17 17 88328 81471 5 821295 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_132 : entry true policyextraS575k17h17 17 17 81471 73723 5 696583 157537 1000000 = true := by
  decide +kernel

private theorem partextraS575k17h17_133 : entry true policyextraS575k17h17 17 17 73723 61897 5 455251 157537 1000000 = true := by
  decide +kernel

private theorem chainextraS575k17h17_134 : ChainAt true policyextraS575k17h17 17 17 61897 157537 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 61897) < 157537)

private theorem chainextraS575k17h17_130 : ChainAt true policyextraS575k17h17 17 17 95195 157537 1000000 :=
  ChainAt.cons partextraS575k17h17_130 (ChainAt.cons partextraS575k17h17_131 (ChainAt.cons partextraS575k17h17_132 (ChainAt.cons partextraS575k17h17_133 (chainextraS575k17h17_134))))

private theorem chainextraS575k17h17_8 : ChainAt true policyextraS575k17h17 17 17 132719 0 1000000 :=
  ChainAt.split (mid:=157537) (ChainAt.cons partextraS575k17h17_9 (ChainAt.cons partextraS575k17h17_10 (ChainAt.cons partextraS575k17h17_11 (ChainAt.cons partextraS575k17h17_12 (chainextraS575k17h17_13))))) (ChainAt.cons partextraS575k17h17_126 (ChainAt.cons partextraS575k17h17_127 (ChainAt.cons partextraS575k17h17_128 (ChainAt.cons partextraS575k17h17_129 (chainextraS575k17h17_130)))))

private theorem coverextraS575k17h17 : Covers true policyextraS575k17h17 17 17 :=
  ChainAt.cons partextraS575k17h17_0 (ChainAt.cons partextraS575k17h17_1 (ChainAt.cons partextraS575k17h17_2 (ChainAt.cons partextraS575k17h17_3 (ChainAt.cons partextraS575k17h17_4 (ChainAt.cons partextraS575k17h17_5 (ChainAt.cons partextraS575k17h17_6 (ChainAt.cons partextraS575k17h17_7 (chainextraS575k17h17_8))))))))

theorem rangeextraS575k17h17 : Section true 575 603 17 17 :=
  section_of (k:=17) (H:=17) (N:=575) (M:=603) (p:=10765) (u:=101245) (P:=41973) coverextraS575k17h17 tollextraS575k17h17 gainextraS575k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
