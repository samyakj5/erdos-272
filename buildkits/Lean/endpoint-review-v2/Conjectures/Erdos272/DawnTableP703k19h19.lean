module

public import Conjectures.Erdos272.DawnForceChain

/-! Refined column bounds for boards 703 to 714, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP703k19h19 : Mid.Policy := ⟨703, 714, 8, 5, 9433, 98549, false⟩

private theorem gainP703k19h19 : WorstPoint.Gram.checkGain false 19 41041 703 12 = true := by
  decide +kernel

private theorem tollP703k19h19 : WorstPoint.hitToll policyP703k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP703k19h19_0 : entry false policyP703k19h19 19 19 254000 147984 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_1 : entry false policyP703k19h19 19 19 147984 123998 4 1541949 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_2 : entry false policyP703k19h19 19 19 123998 109651 4 1411735 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_3 : entry false policyP703k19h19 19 19 109651 98775 5 1327745 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_4 : entry false policyP703k19h19 19 19 98775 91897 5 1260341 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_5 : entry false policyP703k19h19 19 19 91897 87808 5 1215783 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_6 : entry false policyP703k19h19 19 19 87808 84943 5 1188499 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_7 : entry false policyP703k19h19 19 19 84943 83072 5 1169001 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_8 : entry false policyP703k19h19 19 19 83072 81987 5 1156091 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_9 : entry false policyP703k19h19 19 19 81987 81154 5 1148537 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_10 : entry false policyP703k19h19 19 19 81154 80625 5 1142703 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_11 : entry false policyP703k19h19 19 19 80625 80342 5 1138983 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_12 : entry false policyP703k19h19 19 19 80342 79994 5 1136989 0 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_14 : entry false policyP703k19h19 19 19 79994 75203 5 1134531 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_15 : entry false policyP703k19h19 19 19 75203 72709 5 1100129 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_16 : entry false policyP703k19h19 19 19 72709 71420 5 1081787 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_17 : entry false policyP703k19h19 19 19 71420 70654 5 1072183 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_18 : entry false policyP703k19h19 19 19 70654 70187 5 1066435 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_19 : entry false policyP703k19h19 19 19 70187 69964 5 1062915 0 87682 = true := by
  decide +kernel

private theorem partP703k19h19_21 : entry false policyP703k19h19 19 19 69964 67389 5 1061231 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_22 : entry false policyP703k19h19 19 19 67389 65743 5 1041577 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_23 : entry false policyP703k19h19 19 19 65743 63570 4 1028816 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_24 : entry false policyP703k19h19 19 19 63570 60026 4 1011724 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_25 : entry false policyP703k19h19 19 19 60026 54247 4 983210 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_26 : entry false policyP703k19h19 19 19 54247 44792 4 934840 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_27 : entry false policyP703k19h19 19 19 44792 28944 4 849766 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_28 : entry false policyP703k19h19 19 19 28944 1397 4 683718 0 43841 = true := by
  decide +kernel

private theorem partP703k19h19_29 : entry false policyP703k19h19 19 19 1397 0 2 152706 0 43841 = true := by
  decide +kernel

private theorem chainP703k19h19_27 : ChainAt false policyP703k19h19 19 19 44792 0 43841 :=
  ChainAt.cons partP703k19h19_27 (ChainAt.cons partP703k19h19_28 (ChainAt.endAt partP703k19h19_29))

private theorem partP703k19h19_30 : entry false policyP703k19h19 19 19 69964 69285 5 1061231 43841 87682 = true := by
  decide +kernel

private theorem partP703k19h19_31 : entry false policyP703k19h19 19 19 69285 68774 5 1056083 43841 87682 = true := by
  decide +kernel

private theorem partP703k19h19_32 : entry false policyP703k19h19 19 19 68774 68492 5 1052193 43841 87682 = true := by
  decide +kernel

private theorem partP703k19h19_34 : entry false policyP703k19h19 19 19 68492 66869 5 1050041 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_35 : entry false policyP703k19h19 19 19 66869 65843 5 1037563 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_36 : entry false policyP703k19h19 19 19 65843 64449 4 1029596 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_37 : entry false policyP703k19h19 19 19 64449 62195 4 1018674 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_38 : entry false policyP703k19h19 19 19 62195 58565 4 1000758 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_39 : entry false policyP703k19h19 19 19 58565 52694 4 971210 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_40 : entry false policyP703k19h19 19 19 52694 43088 4 921408 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_41 : entry false policyP703k19h19 19 19 43088 27103 4 833506 43841 65761 = true := by
  decide +kernel

private theorem partP703k19h19_42 : entry false policyP703k19h19 19 19 27103 0 4 661720 43841 65761 = true := by
  decide +kernel

private theorem chainP703k19h19_36 : ChainAt false policyP703k19h19 19 19 65843 43841 65761 :=
  ChainAt.cons partP703k19h19_36 (ChainAt.cons partP703k19h19_37 (ChainAt.cons partP703k19h19_38 (ChainAt.cons partP703k19h19_39 (ChainAt.cons partP703k19h19_40 (ChainAt.cons partP703k19h19_41 (ChainAt.endAt partP703k19h19_42))))))

private theorem partP703k19h19_43 : entry false policyP703k19h19 19 19 68492 67491 5 1050041 65761 87682 = true := by
  decide +kernel

private theorem partP703k19h19_44 : entry false policyP703k19h19 19 19 67491 66756 5 1042363 65761 87682 = true := by
  decide +kernel

private theorem partP703k19h19_45 : entry false policyP703k19h19 19 19 66756 66339 5 1036689 65761 87682 = true := by
  decide +kernel

private theorem partP703k19h19_47 : entry false policyP703k19h19 19 19 66339 65225 5 1033457 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_48 : entry false policyP703k19h19 19 19 65225 63507 4 1024768 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_49 : entry false policyP703k19h19 19 19 63507 60695 4 1011224 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_50 : entry false policyP703k19h19 19 19 60695 56151 4 988656 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_51 : entry false policyP703k19h19 19 19 56151 48754 4 951050 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_52 : entry false policyP703k19h19 19 19 48754 36588 4 886414 65761 76721 = true := by
  decide +kernel

private theorem partP703k19h19_53 : entry false policyP703k19h19 19 19 36588 15009 4 768320 65761 76721 = true := by
  decide +kernel

private theorem chainP703k19h19_54 : ChainAt false policyP703k19h19 19 19 15009 65761 76721 :=
  ChainAt.close (by decide +kernel : min 76721 (Maple.exteriorCost 15009) < 65761)

private theorem partP703k19h19_55 : entry false policyP703k19h19 19 19 66339 65393 5 1033457 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_56 : entry false policyP703k19h19 19 19 65393 64140 4 1026084 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_57 : entry false policyP703k19h19 19 19 64140 62122 4 1016236 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_58 : entry false policyP703k19h19 19 19 62122 58839 4 1000172 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_59 : entry false policyP703k19h19 19 19 58839 53542 4 973472 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_60 : entry false policyP703k19h19 19 19 53542 44831 4 928766 76721 87682 = true := by
  decide +kernel

private theorem partP703k19h19_61 : entry false policyP703k19h19 19 19 44831 29913 4 850134 76721 87682 = true := by
  decide +kernel

private theorem chainP703k19h19_62 : ChainAt false policyP703k19h19 19 19 29913 76721 87682 :=
  ChainAt.close (by decide +kernel : min 87682 (Maple.exteriorCost 29913) < 76721)

private theorem chainP703k19h19_46 : ChainAt false policyP703k19h19 19 19 66339 65761 87682 :=
  ChainAt.split (mid:=76721) (ChainAt.cons partP703k19h19_47 (ChainAt.cons partP703k19h19_48 (ChainAt.cons partP703k19h19_49 (ChainAt.cons partP703k19h19_50 (ChainAt.cons partP703k19h19_51 (ChainAt.cons partP703k19h19_52 (ChainAt.cons partP703k19h19_53 (chainP703k19h19_54)))))))) (ChainAt.cons partP703k19h19_55 (ChainAt.cons partP703k19h19_56 (ChainAt.cons partP703k19h19_57 (ChainAt.cons partP703k19h19_58 (ChainAt.cons partP703k19h19_59 (ChainAt.cons partP703k19h19_60 (ChainAt.cons partP703k19h19_61 (chainP703k19h19_62))))))))

private theorem chainP703k19h19_45 : ChainAt false policyP703k19h19 19 19 66756 65761 87682 :=
  ChainAt.cons partP703k19h19_45 (chainP703k19h19_46)

private theorem chainP703k19h19_33 : ChainAt false policyP703k19h19 19 19 68492 43841 87682 :=
  ChainAt.split (mid:=65761) (ChainAt.cons partP703k19h19_34 (ChainAt.cons partP703k19h19_35 (chainP703k19h19_36))) (ChainAt.cons partP703k19h19_43 (ChainAt.cons partP703k19h19_44 (chainP703k19h19_45)))

private theorem chainP703k19h19_20 : ChainAt false policyP703k19h19 19 19 69964 0 87682 :=
  ChainAt.split (mid:=43841) (ChainAt.cons partP703k19h19_21 (ChainAt.cons partP703k19h19_22 (ChainAt.cons partP703k19h19_23 (ChainAt.cons partP703k19h19_24 (ChainAt.cons partP703k19h19_25 (ChainAt.cons partP703k19h19_26 (chainP703k19h19_27))))))) (ChainAt.cons partP703k19h19_30 (ChainAt.cons partP703k19h19_31 (ChainAt.cons partP703k19h19_32 (chainP703k19h19_33))))

private theorem partP703k19h19_63 : entry false policyP703k19h19 19 19 79994 78563 5 1134531 87682 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_64 : entry false policyP703k19h19 19 19 78563 77695 5 1124365 87682 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_65 : entry false policyP703k19h19 19 19 77695 77141 5 1118155 87682 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_66 : entry false policyP703k19h19 19 19 77141 76809 5 1114173 87682 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_67 : entry false policyP703k19h19 19 19 76809 76465 5 1111779 87682 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_69 : entry false policyP703k19h19 19 19 76465 74184 5 1109295 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_70 : entry false policyP703k19h19 19 19 74184 72766 5 1092671 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_71 : entry false policyP703k19h19 19 19 72766 71922 5 1082209 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_72 : entry false policyP703k19h19 19 19 71922 71340 5 1075933 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_73 : entry false policyP703k19h19 19 19 71340 70986 5 1071583 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_74 : entry false policyP703k19h19 19 19 70986 70744 5 1068929 87682 127266 = true := by
  decide +kernel

private theorem partP703k19h19_76 : entry false policyP703k19h19 19 19 70744 69171 5 1067111 87682 107474 = true := by
  decide +kernel

private theorem partP703k19h19_77 : entry false policyP703k19h19 19 19 69171 68113 5 1055217 87682 107474 = true := by
  decide +kernel

private theorem partP703k19h19_78 : entry false policyP703k19h19 19 19 68113 67425 5 1047141 87682 107474 = true := by
  decide +kernel

private theorem partP703k19h19_79 : entry false policyP703k19h19 19 19 67425 66848 5 1041855 87682 107474 = true := by
  decide +kernel

private theorem partP703k19h19_80 : entry false policyP703k19h19 19 19 66848 66487 5 1037401 87682 107474 = true := by
  decide +kernel

private theorem partP703k19h19_82 : entry false policyP703k19h19 19 19 66487 65470 5 1034605 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_83 : entry false policyP703k19h19 19 19 65470 64470 4 1026686 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_84 : entry false policyP703k19h19 19 19 64470 62828 4 1018838 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_85 : entry false policyP703k19h19 19 19 62828 60210 4 1005822 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_86 : entry false policyP703k19h19 19 19 60210 55946 4 984710 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_87 : entry false policyP703k19h19 19 19 55946 48939 4 949318 87682 97578 = true := by
  decide +kernel

private theorem partP703k19h19_88 : entry false policyP703k19h19 19 19 48939 36981 4 888088 87682 97578 = true := by
  decide +kernel

private theorem chainP703k19h19_89 : ChainAt false policyP703k19h19 19 19 36981 87682 97578 :=
  ChainAt.close (by decide +kernel : min 97578 (Maple.exteriorCost 36981) < 87682)

private theorem partP703k19h19_90 : entry false policyP703k19h19 19 19 66487 65423 5 1034605 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_91 : entry false policyP703k19h19 19 19 65423 64576 4 1026318 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_92 : entry false policyP703k19h19 19 19 64576 63216 4 1019674 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_93 : entry false policyP703k19h19 19 19 63216 60981 4 1008912 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_94 : entry false policyP703k19h19 19 19 60981 57319 4 990974 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_95 : entry false policyP703k19h19 19 19 57319 51292 4 960856 97578 107474 = true := by
  decide +kernel

private theorem partP703k19h19_96 : entry false policyP703k19h19 19 19 51292 40752 4 909110 97578 107474 = true := by
  decide +kernel

private theorem chainP703k19h19_97 : ChainAt false policyP703k19h19 19 19 40752 97578 107474 :=
  ChainAt.close (by decide +kernel : min 107474 (Maple.exteriorCost 40752) < 97578)

private theorem chainP703k19h19_81 : ChainAt false policyP703k19h19 19 19 66487 87682 107474 :=
  ChainAt.split (mid:=97578) (ChainAt.cons partP703k19h19_82 (ChainAt.cons partP703k19h19_83 (ChainAt.cons partP703k19h19_84 (ChainAt.cons partP703k19h19_85 (ChainAt.cons partP703k19h19_86 (ChainAt.cons partP703k19h19_87 (ChainAt.cons partP703k19h19_88 (chainP703k19h19_89)))))))) (ChainAt.cons partP703k19h19_90 (ChainAt.cons partP703k19h19_91 (ChainAt.cons partP703k19h19_92 (ChainAt.cons partP703k19h19_93 (ChainAt.cons partP703k19h19_94 (ChainAt.cons partP703k19h19_95 (ChainAt.cons partP703k19h19_96 (chainP703k19h19_97))))))))

private theorem chainP703k19h19_76 : ChainAt false policyP703k19h19 19 19 70744 87682 107474 :=
  ChainAt.cons partP703k19h19_76 (ChainAt.cons partP703k19h19_77 (ChainAt.cons partP703k19h19_78 (ChainAt.cons partP703k19h19_79 (ChainAt.cons partP703k19h19_80 (chainP703k19h19_81)))))

private theorem partP703k19h19_98 : entry false policyP703k19h19 19 19 70744 69297 5 1067111 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_99 : entry false policyP703k19h19 19 19 69297 68174 5 1056175 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_100 : entry false policyP703k19h19 19 19 68174 67428 5 1047609 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_101 : entry false policyP703k19h19 19 19 67428 66662 5 1041879 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_102 : entry false policyP703k19h19 19 19 66662 66185 5 1035961 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_103 : entry false policyP703k19h19 19 19 66185 65858 5 1032259 107474 127266 = true := by
  decide +kernel

private theorem partP703k19h19_105 : entry false policyP703k19h19 19 19 65858 64850 5 1029715 107474 117370 = true := by
  decide +kernel

private theorem partP703k19h19_106 : entry false policyP703k19h19 19 19 64850 63719 4 1021828 107474 117370 = true := by
  decide +kernel

private theorem partP703k19h19_107 : entry false policyP703k19h19 19 19 63719 61833 4 1012906 107474 117370 = true := by
  decide +kernel

private theorem partP703k19h19_108 : entry false policyP703k19h19 19 19 61833 58713 4 997850 107474 117370 = true := by
  decide +kernel

private theorem partP703k19h19_109 : entry false policyP703k19h19 19 19 58713 53429 4 972432 107474 117370 = true := by
  decide +kernel

private theorem partP703k19h19_110 : entry false policyP703k19h19 19 19 53429 43573 4 927790 107474 117370 = true := by
  decide +kernel

private theorem chainP703k19h19_111 : ChainAt false policyP703k19h19 19 19 43573 107474 117370 :=
  ChainAt.close (by decide +kernel : min 117370 (Maple.exteriorCost 43573) < 107474)

private theorem partP703k19h19_112 : entry false policyP703k19h19 19 19 65858 64427 5 1029715 117370 127266 = true := by
  decide +kernel

private theorem partP703k19h19_113 : entry false policyP703k19h19 19 19 64427 62899 4 1018500 117370 127266 = true := by
  decide +kernel

private theorem partP703k19h19_114 : entry false policyP703k19h19 19 19 62899 60330 4 1006388 117370 127266 = true := by
  decide +kernel

private theorem partP703k19h19_115 : entry false policyP703k19h19 19 19 60330 55903 4 985688 117370 127266 = true := by
  decide +kernel

private theorem partP703k19h19_116 : entry false policyP703k19h19 19 19 55903 46784 4 948954 117370 127266 = true := by
  decide +kernel

private theorem chainP703k19h19_117 : ChainAt false policyP703k19h19 19 19 46784 117370 127266 :=
  ChainAt.close (by decide +kernel : min 127266 (Maple.exteriorCost 46784) < 117370)

private theorem chainP703k19h19_104 : ChainAt false policyP703k19h19 19 19 65858 107474 127266 :=
  ChainAt.split (mid:=117370) (ChainAt.cons partP703k19h19_105 (ChainAt.cons partP703k19h19_106 (ChainAt.cons partP703k19h19_107 (ChainAt.cons partP703k19h19_108 (ChainAt.cons partP703k19h19_109 (ChainAt.cons partP703k19h19_110 (chainP703k19h19_111))))))) (ChainAt.cons partP703k19h19_112 (ChainAt.cons partP703k19h19_113 (ChainAt.cons partP703k19h19_114 (ChainAt.cons partP703k19h19_115 (ChainAt.cons partP703k19h19_116 (chainP703k19h19_117))))))

private theorem chainP703k19h19_98 : ChainAt false policyP703k19h19 19 19 70744 107474 127266 :=
  ChainAt.cons partP703k19h19_98 (ChainAt.cons partP703k19h19_99 (ChainAt.cons partP703k19h19_100 (ChainAt.cons partP703k19h19_101 (ChainAt.cons partP703k19h19_102 (ChainAt.cons partP703k19h19_103 (chainP703k19h19_104))))))

private theorem chainP703k19h19_75 : ChainAt false policyP703k19h19 19 19 70744 87682 127266 :=
  ChainAt.split (mid:=107474) (chainP703k19h19_76) (chainP703k19h19_98)

private theorem partP703k19h19_118 : entry false policyP703k19h19 19 19 76465 74361 5 1109295 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_119 : entry false policyP703k19h19 19 19 74361 72503 5 1093971 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_120 : entry false policyP703k19h19 19 19 72503 70847 5 1080257 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_121 : entry false policyP703k19h19 19 19 70847 69253 5 1067885 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_122 : entry false policyP703k19h19 19 19 69253 67601 5 1055841 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_123 : entry false policyP703k19h19 19 19 67601 66084 5 1043209 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_124 : entry false policyP703k19h19 19 19 66084 64257 5 1031475 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_125 : entry false policyP703k19h19 19 19 64257 62180 5 1017161 127266 1000000 = true := by
  decide +kernel

private theorem partP703k19h19_126 : entry false policyP703k19h19 19 19 62180 58187 4 1000638 127266 1000000 = true := by
  decide +kernel

private theorem chainP703k19h19_127 : ChainAt false policyP703k19h19 19 19 58187 127266 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 58187) < 127266)

private theorem chainP703k19h19_125 : ChainAt false policyP703k19h19 19 19 64257 127266 1000000 :=
  ChainAt.cons partP703k19h19_125 (ChainAt.cons partP703k19h19_126 (chainP703k19h19_127))

private theorem chainP703k19h19_68 : ChainAt false policyP703k19h19 19 19 76465 87682 1000000 :=
  ChainAt.split (mid:=127266) (ChainAt.cons partP703k19h19_69 (ChainAt.cons partP703k19h19_70 (ChainAt.cons partP703k19h19_71 (ChainAt.cons partP703k19h19_72 (ChainAt.cons partP703k19h19_73 (ChainAt.cons partP703k19h19_74 (chainP703k19h19_75))))))) (ChainAt.cons partP703k19h19_118 (ChainAt.cons partP703k19h19_119 (ChainAt.cons partP703k19h19_120 (ChainAt.cons partP703k19h19_121 (ChainAt.cons partP703k19h19_122 (ChainAt.cons partP703k19h19_123 (ChainAt.cons partP703k19h19_124 (chainP703k19h19_125))))))))

private theorem chainP703k19h19_13 : ChainAt false policyP703k19h19 19 19 79994 0 1000000 :=
  ChainAt.split (mid:=87682) (ChainAt.cons partP703k19h19_14 (ChainAt.cons partP703k19h19_15 (ChainAt.cons partP703k19h19_16 (ChainAt.cons partP703k19h19_17 (ChainAt.cons partP703k19h19_18 (ChainAt.cons partP703k19h19_19 (chainP703k19h19_20))))))) (ChainAt.cons partP703k19h19_63 (ChainAt.cons partP703k19h19_64 (ChainAt.cons partP703k19h19_65 (ChainAt.cons partP703k19h19_66 (ChainAt.cons partP703k19h19_67 (chainP703k19h19_68))))))

private theorem coverP703k19h19 : Covers false policyP703k19h19 19 19 :=
  ChainAt.cons partP703k19h19_0 (ChainAt.cons partP703k19h19_1 (ChainAt.cons partP703k19h19_2 (ChainAt.cons partP703k19h19_3 (ChainAt.cons partP703k19h19_4 (ChainAt.cons partP703k19h19_5 (ChainAt.cons partP703k19h19_6 (ChainAt.cons partP703k19h19_7 (ChainAt.cons partP703k19h19_8 (ChainAt.cons partP703k19h19_9 (ChainAt.cons partP703k19h19_10 (ChainAt.cons partP703k19h19_11 (ChainAt.cons partP703k19h19_12 (chainP703k19h19_13)))))))))))))

theorem rangeP703k19h19 : Section false 703 714 19 19 :=
  section_of (p:=9433) (u:=98549) (P:=41041) coverP703k19h19 tollP703k19h19 gainP703k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnForceCheck
