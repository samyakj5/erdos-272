module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 597 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL597k17h17 : Mid.Policy := ⟨597, 603, 8, 5, 9822, 101763, false⟩

private theorem gainL597k17h17 : WorstPoint.Gram.checkGain true 16 39472 597 7 = true := by
  decide +kernel

private theorem tollL597k17h17 : WorstPoint.crestToll policyL597k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL597k17h17_0 : entry false policyL597k17h17 17 17 254000 157760 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_1 : entry false policyL597k17h17 17 17 157760 137640 4 1592273 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_2 : entry false policyL597k17h17 17 17 137640 126951 4 1487507 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_3 : entry false policyL597k17h17 17 17 126951 120979 4 1428719 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_4 : entry false policyL597k17h17 17 17 120979 112262 4 1394793 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_5 : entry false policyL597k17h17 17 17 112262 105297 4 1343733 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_6 : entry false policyL597k17h17 17 17 105297 100451 4 1301491 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_7 : entry false policyL597k17h17 17 17 100451 97216 4 1271273 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_8 : entry false policyL597k17h17 17 17 97216 95130 4 1250691 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_9 : entry false policyL597k17h17 17 17 95130 93799 4 1237239 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_10 : entry false policyL597k17h17 17 17 93799 92952 4 1228577 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_11 : entry false policyL597k17h17 17 17 92952 92219 4 1223033 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_12 : entry false policyL597k17h17 17 17 92219 91761 4 1218215 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_13 : entry false policyL597k17h17 17 17 91761 91483 4 1215195 0 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_15 : entry false policyL597k17h17 17 17 91483 85800 4 1213359 0 101858 = true := by
  decide +kernel

private theorem partL597k17h17_16 : entry false policyL597k17h17 17 17 85800 82992 4 1175177 0 101858 = true := by
  decide +kernel

private theorem partL597k17h17_17 : entry false policyL597k17h17 17 17 82992 81282 4 1155845 0 101858 = true := by
  decide +kernel

private theorem partL597k17h17_18 : entry false policyL597k17h17 17 17 81282 80407 4 1143911 0 101858 = true := by
  decide +kernel

private theorem partL597k17h17_19 : entry false policyL597k17h17 17 17 80407 79990 4 1137757 0 101858 = true := by
  decide +kernel

private theorem partL597k17h17_21 : entry false policyL597k17h17 17 17 79990 76967 4 1134813 0 50929 = true := by
  decide +kernel

private theorem partL597k17h17_22 : entry false policyL597k17h17 17 17 76967 75417 4 1113229 0 50929 = true := by
  decide +kernel

private theorem partL597k17h17_23 : entry false policyL597k17h17 17 17 75417 74663 4 1101999 0 50929 = true := by
  decide +kernel

private theorem partL597k17h17_24 : entry false policyL597k17h17 17 17 74663 74296 4 1096493 0 50929 = true := by
  decide +kernel

private theorem partL597k17h17_26 : entry false policyL597k17h17 17 17 74296 72520 4 1093803 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_27 : entry false policyL597k17h17 17 17 72520 71567 4 1080693 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_28 : entry false policyL597k17h17 17 17 71567 70481 4 782137855728 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_29 : entry false policyL597k17h17 17 17 70481 68888 4 786753852194 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_30 : entry false policyL597k17h17 17 17 68888 66450 4 793545846916 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_31 : entry false policyL597k17h17 17 17 66450 62760 4 803987838612 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_32 : entry false policyL597k17h17 17 17 62760 57188 4 819903825490 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_33 : entry false policyL597k17h17 17 17 57188 48708 4 844199804270 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_34 : entry false policyL597k17h17 17 17 48708 35718 4 881811768116 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_35 : entry false policyL597k17h17 17 17 35718 15326 4 941017700496 0 25464 = true := by
  decide +kernel

private theorem partL597k17h17_36 : entry false policyL597k17h17 17 17 15326 0 2 498704 0 25464 = true := by
  decide +kernel

private theorem chainL597k17h17_27 : ChainAt false policyL597k17h17 17 17 72520 0 25464 :=
  ChainAt.cons partL597k17h17_27 (ChainAt.cons partL597k17h17_28 (ChainAt.cons partL597k17h17_29 (ChainAt.cons partL597k17h17_30 (ChainAt.cons partL597k17h17_31 (ChainAt.cons partL597k17h17_32 (ChainAt.cons partL597k17h17_33 (ChainAt.cons partL597k17h17_34 (ChainAt.cons partL597k17h17_35 (ChainAt.endAt partL597k17h17_36)))))))))

private theorem partL597k17h17_37 : entry false policyL597k17h17 17 17 74296 73044 4 1048229 25464 50929 = true := by
  decide +kernel

private theorem partL597k17h17_38 : entry false policyL597k17h17 17 17 73044 72390 4 1038099 25464 50929 = true := by
  decide +kernel

private theorem partL597k17h17_39 : entry false policyL597k17h17 17 17 72390 72011 4 1032765 25464 50929 = true := by
  decide +kernel

private theorem partL597k17h17_41 : entry false policyL597k17h17 17 17 72011 69890 4 682965712624 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_42 : entry false policyL597k17h17 17 17 69890 66691 4 691843703946 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_43 : entry false policyL597k17h17 17 17 66691 61816 4 705311690306 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_44 : entry false policyL597k17h17 17 17 61816 54321 4 726021668118 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_45 : entry false policyL597k17h17 17 17 54321 42768 4 758317630078 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_46 : entry false policyL597k17h17 17 17 42768 24574 4 809239558782 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_47 : entry false policyL597k17h17 17 17 24574 0 3 492692 25464 38196 = true := by
  decide +kernel

private theorem partL597k17h17_48 : entry false policyL597k17h17 17 17 72011 70821 4 634767637948 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_49 : entry false policyL597k17h17 17 17 70821 69049 4 639707632518 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_50 : entry false policyL597k17h17 17 17 69049 66335 4 647083624232 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_51 : entry false policyL597k17h17 17 17 66335 62199 4 658439611054 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_52 : entry false policyL597k17h17 17 17 62199 55901 4 675875589714 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_53 : entry false policyL597k17h17 17 17 55901 46158 4 702739553798 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_54 : entry false policyL597k17h17 17 17 46158 30905 4 745079487398 38196 50929 = true := by
  decide +kernel

private theorem partL597k17h17_55 : entry false policyL597k17h17 17 17 30905 5677 4 521206 38196 50929 = true := by
  decide +kernel

private theorem chainL597k17h17_56 : ChainAt false policyL597k17h17 17 17 5677 38196 50929 :=
  ChainAt.close (by decide +kernel : min 50929 (Maple.exteriorCost 5677) < 38196)

private theorem chainL597k17h17_40 : ChainAt false policyL597k17h17 17 17 72011 25464 50929 :=
  ChainAt.split (mid:=38196) (ChainAt.cons partL597k17h17_41 (ChainAt.cons partL597k17h17_42 (ChainAt.cons partL597k17h17_43 (ChainAt.cons partL597k17h17_44 (ChainAt.cons partL597k17h17_45 (ChainAt.cons partL597k17h17_46 (ChainAt.endAt partL597k17h17_47))))))) (ChainAt.cons partL597k17h17_48 (ChainAt.cons partL597k17h17_49 (ChainAt.cons partL597k17h17_50 (ChainAt.cons partL597k17h17_51 (ChainAt.cons partL597k17h17_52 (ChainAt.cons partL597k17h17_53 (ChainAt.cons partL597k17h17_54 (ChainAt.cons partL597k17h17_55 (chainL597k17h17_56)))))))))

private theorem chainL597k17h17_38 : ChainAt false policyL597k17h17 17 17 73044 25464 50929 :=
  ChainAt.cons partL597k17h17_38 (ChainAt.cons partL597k17h17_39 (chainL597k17h17_40))

private theorem chainL597k17h17_25 : ChainAt false policyL597k17h17 17 17 74296 0 50929 :=
  ChainAt.split (mid:=25464) (ChainAt.cons partL597k17h17_26 (chainL597k17h17_27)) (ChainAt.cons partL597k17h17_37 (chainL597k17h17_38))

private theorem partL597k17h17_57 : entry false policyL597k17h17 17 17 79990 77829 4 1044935 50929 101858 = true := by
  decide +kernel

private theorem partL597k17h17_58 : entry false policyL597k17h17 17 17 77829 76707 4 1026351 50929 101858 = true := by
  decide +kernel

private theorem partL597k17h17_59 : entry false policyL597k17h17 17 17 76707 76095 4 1016553 50929 101858 = true := by
  decide +kernel

private theorem partL597k17h17_60 : entry false policyL597k17h17 17 17 76095 75747 4 1011165 50929 101858 = true := by
  decide +kernel

private theorem partL597k17h17_62 : entry false policyL597k17h17 17 17 75747 74026 4 1008085 50929 76393 = true := by
  decide +kernel

private theorem partL597k17h17_63 : entry false policyL597k17h17 17 17 74026 73160 4 992703 50929 76393 = true := by
  decide +kernel

private theorem partL597k17h17_64 : entry false policyL597k17h17 17 17 73160 72651 4 984861 50929 76393 = true := by
  decide +kernel

private theorem partL597k17h17_65 : entry false policyL597k17h17 17 17 72651 72357 4 980219 50929 76393 = true := by
  decide +kernel

private theorem partL597k17h17_67 : entry false policyL597k17h17 17 17 72357 71331 4 977525 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_68 : entry false policyL597k17h17 17 17 71331 70660 4 589655557716 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_69 : entry false policyL597k17h17 17 17 70660 69679 4 592423554238 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_70 : entry false policyL597k17h17 17 17 69679 68164 4 596475549078 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_71 : entry false policyL597k17h17 17 17 68164 65868 4 602751540926 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_72 : entry false policyL597k17h17 17 17 65868 62363 4 612301528120 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_73 : entry false policyL597k17h17 17 17 62363 57015 4 626973507422 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_74 : entry false policyL597k17h17 17 17 57015 48754 4 649579472710 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_75 : entry false policyL597k17h17 17 17 48754 35788 4 685043409286 50929 63661 = true := by
  decide +kernel

private theorem partL597k17h17_76 : entry false policyL597k17h17 17 17 35788 14468 4 742121266478 50929 63661 = true := by
  decide +kernel

private theorem chainL597k17h17_77 : ChainAt false policyL597k17h17 17 17 14468 50929 63661 :=
  ChainAt.close (by decide +kernel : min 63661 (Maple.exteriorCost 14468) < 50929)

private theorem partL597k17h17_78 : entry false policyL597k17h17 17 17 72357 71250 4 946085 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_79 : entry false policyL597k17h17 17 17 71250 70393 5 935149 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_80 : entry false policyL597k17h17 17 17 70393 69739 5 926579 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_81 : entry false policyL597k17h17 17 17 69739 69047 4 548539468514 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_82 : entry false policyL597k17h17 17 17 69047 67984 4 551381464310 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_83 : entry false policyL597k17h17 17 17 67984 66372 4 555757457736 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_84 : entry false policyL597k17h17 17 17 66372 63891 4 562413447482 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_85 : entry false policyL597k17h17 17 17 63891 60095 4 572701430980 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_86 : entry false policyL597k17h17 17 17 60095 54211 4 588547403808 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_87 : entry false policyL597k17h17 17 17 54211 45018 4 613375356006 63661 76393 = true := by
  decide +kernel

private theorem partL597k17h17_88 : entry false policyL597k17h17 17 17 45018 30258 4 652835260334 63661 76393 = true := by
  decide +kernel

private theorem chainL597k17h17_89 : ChainAt false policyL597k17h17 17 17 30258 63661 76393 :=
  ChainAt.close (by decide +kernel : min 76393 (Maple.exteriorCost 30258) < 63661)

private theorem chainL597k17h17_88 : ChainAt false policyL597k17h17 17 17 45018 63661 76393 :=
  ChainAt.cons partL597k17h17_88 (chainL597k17h17_89)

private theorem chainL597k17h17_66 : ChainAt false policyL597k17h17 17 17 72357 50929 76393 :=
  ChainAt.split (mid:=63661) (ChainAt.cons partL597k17h17_67 (ChainAt.cons partL597k17h17_68 (ChainAt.cons partL597k17h17_69 (ChainAt.cons partL597k17h17_70 (ChainAt.cons partL597k17h17_71 (ChainAt.cons partL597k17h17_72 (ChainAt.cons partL597k17h17_73 (ChainAt.cons partL597k17h17_74 (ChainAt.cons partL597k17h17_75 (ChainAt.cons partL597k17h17_76 (chainL597k17h17_77))))))))))) (ChainAt.cons partL597k17h17_78 (ChainAt.cons partL597k17h17_79 (ChainAt.cons partL597k17h17_80 (ChainAt.cons partL597k17h17_81 (ChainAt.cons partL597k17h17_82 (ChainAt.cons partL597k17h17_83 (ChainAt.cons partL597k17h17_84 (ChainAt.cons partL597k17h17_85 (ChainAt.cons partL597k17h17_86 (ChainAt.cons partL597k17h17_87 (chainL597k17h17_88)))))))))))

private theorem chainL597k17h17_63 : ChainAt false policyL597k17h17 17 17 74026 50929 76393 :=
  ChainAt.cons partL597k17h17_63 (ChainAt.cons partL597k17h17_64 (ChainAt.cons partL597k17h17_65 (chainL597k17h17_66)))

private theorem partL597k17h17_90 : entry false policyL597k17h17 17 17 75747 73994 4 946331 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_91 : entry false policyL597k17h17 17 17 73994 73034 4 928375 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_92 : entry false policyL597k17h17 17 17 73034 72419 4 918363 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_93 : entry false policyL597k17h17 17 17 72419 72021 5 911879 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_94 : entry false policyL597k17h17 17 17 72021 71717 5 907653 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_95 : entry false policyL597k17h17 17 17 71717 71468 5 904409 76393 101858 = true := by
  decide +kernel

private theorem partL597k17h17_97 : entry false policyL597k17h17 17 17 71468 70066 5 901743 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_98 : entry false policyL597k17h17 17 17 70066 68924 5 886541 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_99 : entry false policyL597k17h17 17 17 68924 67898 5 873921 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_100 : entry false policyL597k17h17 17 17 67898 66907 4 508649371038 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_101 : entry false policyL597k17h17 17 17 66907 65352 4 512709363780 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_102 : entry false policyL597k17h17 17 17 65352 63004 4 519099352028 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_103 : entry false policyL597k17h17 17 17 63004 59359 4 528787333360 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_104 : entry false policyL597k17h17 17 17 59359 53645 4 543921301834 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_105 : entry false policyL597k17h17 17 17 53645 44542 4 567891244302 76393 89125 = true := by
  decide +kernel

private theorem partL597k17h17_106 : entry false policyL597k17h17 17 17 44542 29367 4 606717116384 76393 89125 = true := by
  decide +kernel

private theorem chainL597k17h17_107 : ChainAt false policyL597k17h17 17 17 29367 76393 89125 :=
  ChainAt.close (by decide +kernel : min 89125 (Maple.exteriorCost 29367) < 76393)

private theorem chainL597k17h17_105 : ChainAt false policyL597k17h17 17 17 53645 76393 89125 :=
  ChainAt.cons partL597k17h17_105 (ChainAt.cons partL597k17h17_106 (chainL597k17h17_107))

private theorem partL597k17h17_108 : entry false policyL597k17h17 17 17 71468 69332 5 861659 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_109 : entry false policyL597k17h17 17 17 69332 67475 5 836045 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_110 : entry false policyL597k17h17 17 17 67475 65800 5 812931 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_111 : entry false policyL597k17h17 17 17 65800 64136 4 470011261338 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_112 : entry false policyL597k17h17 17 17 64136 61518 4 476819245902 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_113 : entry false policyL597k17h17 17 17 61518 57351 4 487577219846 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_114 : entry false policyL597k17h17 17 17 57351 50726 4 504825172784 89125 101858 = true := by
  decide +kernel

private theorem partL597k17h17_115 : entry false policyL597k17h17 17 17 50726 39617 4 532569075424 89125 101858 = true := by
  decide +kernel

private theorem chainL597k17h17_116 : ChainAt false policyL597k17h17 17 17 39617 89125 101858 :=
  ChainAt.close (by decide +kernel : min 101858 (Maple.exteriorCost 39617) < 89125)

private theorem chainL597k17h17_96 : ChainAt false policyL597k17h17 17 17 71468 76393 101858 :=
  ChainAt.split (mid:=89125) (ChainAt.cons partL597k17h17_97 (ChainAt.cons partL597k17h17_98 (ChainAt.cons partL597k17h17_99 (ChainAt.cons partL597k17h17_100 (ChainAt.cons partL597k17h17_101 (ChainAt.cons partL597k17h17_102 (ChainAt.cons partL597k17h17_103 (ChainAt.cons partL597k17h17_104 (chainL597k17h17_105))))))))) (ChainAt.cons partL597k17h17_108 (ChainAt.cons partL597k17h17_109 (ChainAt.cons partL597k17h17_110 (ChainAt.cons partL597k17h17_111 (ChainAt.cons partL597k17h17_112 (ChainAt.cons partL597k17h17_113 (ChainAt.cons partL597k17h17_114 (ChainAt.cons partL597k17h17_115 (chainL597k17h17_116)))))))))

private theorem chainL597k17h17_91 : ChainAt false policyL597k17h17 17 17 73994 76393 101858 :=
  ChainAt.cons partL597k17h17_91 (ChainAt.cons partL597k17h17_92 (ChainAt.cons partL597k17h17_93 (ChainAt.cons partL597k17h17_94 (ChainAt.cons partL597k17h17_95 (chainL597k17h17_96)))))

private theorem chainL597k17h17_61 : ChainAt false policyL597k17h17 17 17 75747 50929 101858 :=
  ChainAt.split (mid:=76393) (ChainAt.cons partL597k17h17_62 (chainL597k17h17_63)) (ChainAt.cons partL597k17h17_90 (chainL597k17h17_91))

private theorem chainL597k17h17_20 : ChainAt false policyL597k17h17 17 17 79990 0 101858 :=
  ChainAt.split (mid:=50929) (ChainAt.cons partL597k17h17_21 (ChainAt.cons partL597k17h17_22 (ChainAt.cons partL597k17h17_23 (ChainAt.cons partL597k17h17_24 (chainL597k17h17_25))))) (ChainAt.cons partL597k17h17_57 (ChainAt.cons partL597k17h17_58 (ChainAt.cons partL597k17h17_59 (ChainAt.cons partL597k17h17_60 (chainL597k17h17_61)))))

private theorem partL597k17h17_117 : entry false policyL597k17h17 17 17 91483 87234 4 1038109 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_118 : entry false policyL597k17h17 17 17 87234 84181 4 996139 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_119 : entry false policyL597k17h17 17 17 84181 81812 4 964547 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_120 : entry false policyL597k17h17 17 17 81812 80102 4 939095 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_121 : entry false policyL597k17h17 17 17 80102 78835 4 920157 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_122 : entry false policyL597k17h17 17 17 78835 77953 4 905795 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_123 : entry false policyL597k17h17 17 17 77953 77243 4 895621 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_124 : entry false policyL597k17h17 17 17 77243 76692 4 887319 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_125 : entry false policyL597k17h17 17 17 76692 76300 4 880807 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_126 : entry false policyL597k17h17 17 17 76300 76022 4 876135 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_127 : entry false policyL597k17h17 17 17 76022 75745 4 872801 101858 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_129 : entry false policyL597k17h17 17 17 75745 73822 4 869463 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_130 : entry false policyL597k17h17 17 17 73822 72104 5 845811 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_131 : entry false policyL597k17h17 17 17 72104 70461 5 823913 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_132 : entry false policyL597k17h17 17 17 70461 69048 5 802217 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_133 : entry false policyL597k17h17 17 17 69048 67417 5 782905 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_134 : entry false policyL597k17h17 17 17 67417 65844 5 759775 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_135 : entry false policyL597k17h17 17 17 65844 64351 5 736511 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_136 : entry false policyL597k17h17 17 17 64351 62763 5 713441 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_137 : entry false policyL597k17h17 17 17 62763 61167 5 687691 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_138 : entry false policyL597k17h17 17 17 61167 59122 5 660337 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_139 : entry false policyL597k17h17 17 17 59122 56098 4 622664 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_140 : entry false policyL597k17h17 17 17 56098 49528 4 462795022448 101858 133491 = true := by
  decide +kernel

private theorem partL597k17h17_141 : entry false policyL597k17h17 17 17 49528 32554 4 490190835562 101858 133491 = true := by
  decide +kernel

private theorem chainL597k17h17_142 : ChainAt false policyL597k17h17 17 17 32554 101858 133491 :=
  ChainAt.close (by decide +kernel : min 133491 (Maple.exteriorCost 32554) < 101858)

private theorem chainL597k17h17_129 : ChainAt false policyL597k17h17 17 17 75745 101858 133491 :=
  ChainAt.cons partL597k17h17_129 (ChainAt.cons partL597k17h17_130 (ChainAt.cons partL597k17h17_131 (ChainAt.cons partL597k17h17_132 (ChainAt.cons partL597k17h17_133 (ChainAt.cons partL597k17h17_134 (ChainAt.cons partL597k17h17_135 (ChainAt.cons partL597k17h17_136 (ChainAt.cons partL597k17h17_137 (ChainAt.cons partL597k17h17_138 (ChainAt.cons partL597k17h17_139 (ChainAt.cons partL597k17h17_140 (ChainAt.cons partL597k17h17_141 (chainL597k17h17_142)))))))))))))

private theorem partL597k17h17_143 : entry false policyL597k17h17 17 17 75745 70054 5 734467 133491 1000000 = true := by
  decide +kernel

private theorem partL597k17h17_144 : entry false policyL597k17h17 17 17 70054 62021 5 622937 133491 1000000 = true := by
  decide +kernel

private theorem chainL597k17h17_145 : ChainAt false policyL597k17h17 17 17 62021 133491 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62021) < 133491)

private theorem chainL597k17h17_143 : ChainAt false policyL597k17h17 17 17 75745 133491 1000000 :=
  ChainAt.cons partL597k17h17_143 (ChainAt.cons partL597k17h17_144 (chainL597k17h17_145))

private theorem chainL597k17h17_128 : ChainAt false policyL597k17h17 17 17 75745 101858 1000000 :=
  ChainAt.split (mid:=133491) (chainL597k17h17_129) (chainL597k17h17_143)

private theorem chainL597k17h17_14 : ChainAt false policyL597k17h17 17 17 91483 0 1000000 :=
  ChainAt.split (mid:=101858) (ChainAt.cons partL597k17h17_15 (ChainAt.cons partL597k17h17_16 (ChainAt.cons partL597k17h17_17 (ChainAt.cons partL597k17h17_18 (ChainAt.cons partL597k17h17_19 (chainL597k17h17_20)))))) (ChainAt.cons partL597k17h17_117 (ChainAt.cons partL597k17h17_118 (ChainAt.cons partL597k17h17_119 (ChainAt.cons partL597k17h17_120 (ChainAt.cons partL597k17h17_121 (ChainAt.cons partL597k17h17_122 (ChainAt.cons partL597k17h17_123 (ChainAt.cons partL597k17h17_124 (ChainAt.cons partL597k17h17_125 (ChainAt.cons partL597k17h17_126 (ChainAt.cons partL597k17h17_127 (chainL597k17h17_128))))))))))))

private theorem chainL597k17h17_13 : ChainAt false policyL597k17h17 17 17 91761 0 1000000 :=
  ChainAt.cons partL597k17h17_13 (chainL597k17h17_14)

private theorem coverL597k17h17 : Covers false policyL597k17h17 17 17 :=
  ChainAt.cons partL597k17h17_0 (ChainAt.cons partL597k17h17_1 (ChainAt.cons partL597k17h17_2 (ChainAt.cons partL597k17h17_3 (ChainAt.cons partL597k17h17_4 (ChainAt.cons partL597k17h17_5 (ChainAt.cons partL597k17h17_6 (ChainAt.cons partL597k17h17_7 (ChainAt.cons partL597k17h17_8 (ChainAt.cons partL597k17h17_9 (ChainAt.cons partL597k17h17_10 (ChainAt.cons partL597k17h17_11 (ChainAt.cons partL597k17h17_12 (chainL597k17h17_13)))))))))))))

theorem rangeL597k17h17 : Section 597 603 17 17 :=
  section_of (p:=9822) (u:=101763) (P:=39472) coverL597k17h17 tollL597k17h17 gainL597k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
