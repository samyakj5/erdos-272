module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 748 to 754, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW748k20h20 : Mid.Policy := ⟨748, 754, 8, 5, 9050, 98729, false⟩

private theorem gainW748k20h20 : WorstPoint.Gram.checkGain false 20 43592 748 7 = true := by
  decide +kernel

private theorem tollW748k20h20 : WorstPoint.hitToll policyW748k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW748k20h20_0 : entry false policyW748k20h20 20 20 254000 141633 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_1 : entry false policyW748k20h20 20 20 141633 123663 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_2 : entry false policyW748k20h20 20 20 123663 111023 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_3 : entry false policyW748k20h20 20 20 111023 102192 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_4 : entry false policyW748k20h20 20 20 102192 97027 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_5 : entry false policyW748k20h20 20 20 97027 94192 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_6 : entry false policyW748k20h20 20 20 94192 92604 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_7 : entry false policyW748k20h20 20 20 92604 91819 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_8 : entry false policyW748k20h20 20 20 91819 91430 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_9 : entry false policyW748k20h20 20 20 91430 91184 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_11 : entry false policyW748k20h20 20 20 91184 86101 5 1999 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_12 : entry false policyW748k20h20 20 20 86101 83692 5 1999 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_13 : entry false policyW748k20h20 20 20 83692 82574 5 1999 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_14 : entry false policyW748k20h20 20 20 82574 80740 5 1312527 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_15 : entry false policyW748k20h20 20 20 80740 79353 5 1230009 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_16 : entry false policyW748k20h20 20 20 79353 78654 5 1198237 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_17 : entry false policyW748k20h20 20 20 78654 78247 5 1184827 0 101483 = true := by
  decide +kernel

private theorem partW748k20h20_19 : entry false policyW748k20h20 20 20 78247 75430 5 1177559 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_20 : entry false policyW748k20h20 20 20 75430 73962 5 1134511 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_21 : entry false policyW748k20h20 20 20 73962 71930 5 1115464 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_22 : entry false policyW748k20h20 20 20 71930 68805 5 1091594 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_23 : entry false policyW748k20h20 20 20 68805 64247 5 1058948 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_24 : entry false policyW748k20h20 20 20 64247 57477 5 1017376 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_25 : entry false policyW748k20h20 20 20 57477 47446 5 961776 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_26 : entry false policyW748k20h20 20 20 47446 31620 5 874086 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_27 : entry false policyW748k20h20 20 20 31620 4694 4 714082 0 50741 = true := by
  decide +kernel

private theorem partW748k20h20_28 : entry false policyW748k20h20 20 20 4694 0 2 276852 0 50741 = true := by
  decide +kernel

private theorem chainW748k20h20_27 : ChainAt false policyW748k20h20 20 20 31620 0 50741 :=
  ChainAt.cons partW748k20h20_27 (ChainAt.endAt partW748k20h20_28)

private theorem partW748k20h20_29 : entry false policyW748k20h20 20 20 78247 77551 5 1177559 50741 101483 = true := by
  decide +kernel

private theorem partW748k20h20_30 : entry false policyW748k20h20 20 20 77551 77183 5 1165873 50741 101483 = true := by
  decide +kernel

private theorem partW748k20h20_32 : entry false policyW748k20h20 20 20 77183 75423 5 1160017 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_33 : entry false policyW748k20h20 20 20 75423 74476 5 1134415 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_34 : entry false policyW748k20h20 20 20 74476 73151 5 1121936 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_35 : entry false policyW748k20h20 20 20 73151 71107 5 1105634 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_36 : entry false policyW748k20h20 20 20 71107 68073 5 1082580 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_37 : entry false policyW748k20h20 20 20 68073 63635 5 1051854 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_38 : entry false policyW748k20h20 20 20 63635 56926 5 1012208 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_39 : entry false policyW748k20h20 20 20 56926 46839 5 957168 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_40 : entry false policyW748k20h20 20 20 46839 30561 5 868494 50741 76112 = true := by
  decide +kernel

private theorem partW748k20h20_41 : entry false policyW748k20h20 20 20 30561 775 5 702070 50741 76112 = true := by
  decide +kernel

private theorem chainW748k20h20_42 : ChainAt false policyW748k20h20 20 20 775 50741 76112 :=
  ChainAt.close (by decide +kernel : min 76112 (Maple.exteriorCost 775) < 50741)

private theorem chainW748k20h20_37 : ChainAt false policyW748k20h20 20 20 68073 50741 76112 :=
  ChainAt.cons partW748k20h20_37 (ChainAt.cons partW748k20h20_38 (ChainAt.cons partW748k20h20_39 (ChainAt.cons partW748k20h20_40 (ChainAt.cons partW748k20h20_41 (chainW748k20h20_42)))))

private theorem partW748k20h20_43 : entry false policyW748k20h20 20 20 77183 76284 5 1160017 76112 101483 = true := by
  decide +kernel

private theorem partW748k20h20_44 : entry false policyW748k20h20 20 20 76284 75810 5 1146495 76112 101483 = true := by
  decide +kernel

private theorem partW748k20h20_45 : entry false policyW748k20h20 20 20 75810 75499 5 1139751 76112 101483 = true := by
  decide +kernel

private theorem partW748k20h20_47 : entry false policyW748k20h20 20 20 75499 74289 5 1135451 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_48 : entry false policyW748k20h20 20 20 74289 72701 5 1119558 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_49 : entry false policyW748k20h20 20 20 72701 70295 5 1100360 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_50 : entry false policyW748k20h20 20 20 70295 66629 5 1073996 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_51 : entry false policyW748k20h20 20 20 66629 61119 5 1038362 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_52 : entry false policyW748k20h20 20 20 61119 52678 5 991692 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_53 : entry false policyW748k20h20 20 20 52678 39305 5 920868 76112 88797 = true := by
  decide +kernel

private theorem partW748k20h20_54 : entry false policyW748k20h20 20 20 39305 14733 5 795820 76112 88797 = true := by
  decide +kernel

private theorem chainW748k20h20_55 : ChainAt false policyW748k20h20 20 20 14733 76112 88797 :=
  ChainAt.close (by decide +kernel : min 88797 (Maple.exteriorCost 14733) < 76112)

private theorem chainW748k20h20_48 : ChainAt false policyW748k20h20 20 20 74289 76112 88797 :=
  ChainAt.cons partW748k20h20_48 (ChainAt.cons partW748k20h20_49 (ChainAt.cons partW748k20h20_50 (ChainAt.cons partW748k20h20_51 (ChainAt.cons partW748k20h20_52 (ChainAt.cons partW748k20h20_53 (ChainAt.cons partW748k20h20_54 (chainW748k20h20_55)))))))

private theorem partW748k20h20_56 : entry false policyW748k20h20 20 20 75499 74582 5 1135451 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_57 : entry false policyW748k20h20 20 20 74582 73380 5 1123294 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_58 : entry false policyW748k20h20 20 20 73380 71618 5 1108366 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_59 : entry false policyW748k20h20 20 20 71618 68881 5 1088138 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_60 : entry false policyW748k20h20 20 20 68881 64722 5 1059696 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_61 : entry false policyW748k20h20 20 20 64722 58236 5 1021448 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_62 : entry false policyW748k20h20 20 20 58236 48203 5 968086 88797 101483 = true := by
  decide +kernel

private theorem partW748k20h20_63 : entry false policyW748k20h20 20 20 48203 30717 5 881008 88797 101483 = true := by
  decide +kernel

private theorem chainW748k20h20_64 : ChainAt false policyW748k20h20 20 20 30717 88797 101483 :=
  ChainAt.close (by decide +kernel : min 101483 (Maple.exteriorCost 30717) < 88797)

private theorem chainW748k20h20_57 : ChainAt false policyW748k20h20 20 20 74582 88797 101483 :=
  ChainAt.cons partW748k20h20_57 (ChainAt.cons partW748k20h20_58 (ChainAt.cons partW748k20h20_59 (ChainAt.cons partW748k20h20_60 (ChainAt.cons partW748k20h20_61 (ChainAt.cons partW748k20h20_62 (ChainAt.cons partW748k20h20_63 (chainW748k20h20_64)))))))

private theorem chainW748k20h20_46 : ChainAt false policyW748k20h20 20 20 75499 76112 101483 :=
  ChainAt.split (mid:=88797) (ChainAt.cons partW748k20h20_47 (chainW748k20h20_48)) (ChainAt.cons partW748k20h20_56 (chainW748k20h20_57))

private theorem chainW748k20h20_31 : ChainAt false policyW748k20h20 20 20 77183 50741 101483 :=
  ChainAt.split (mid:=76112) (ChainAt.cons partW748k20h20_32 (ChainAt.cons partW748k20h20_33 (ChainAt.cons partW748k20h20_34 (ChainAt.cons partW748k20h20_35 (ChainAt.cons partW748k20h20_36 (chainW748k20h20_37)))))) (ChainAt.cons partW748k20h20_43 (ChainAt.cons partW748k20h20_44 (ChainAt.cons partW748k20h20_45 (chainW748k20h20_46))))

private theorem chainW748k20h20_18 : ChainAt false policyW748k20h20 20 20 78247 0 101483 :=
  ChainAt.split (mid:=50741) (ChainAt.cons partW748k20h20_19 (ChainAt.cons partW748k20h20_20 (ChainAt.cons partW748k20h20_21 (ChainAt.cons partW748k20h20_22 (ChainAt.cons partW748k20h20_23 (ChainAt.cons partW748k20h20_24 (ChainAt.cons partW748k20h20_25 (ChainAt.cons partW748k20h20_26 (chainW748k20h20_27))))))))) (ChainAt.cons partW748k20h20_29 (ChainAt.cons partW748k20h20_30 (chainW748k20h20_31)))

private theorem chainW748k20h20_13 : ChainAt false policyW748k20h20 20 20 83692 0 101483 :=
  ChainAt.cons partW748k20h20_13 (ChainAt.cons partW748k20h20_14 (ChainAt.cons partW748k20h20_15 (ChainAt.cons partW748k20h20_16 (ChainAt.cons partW748k20h20_17 (chainW748k20h20_18)))))

private theorem partW748k20h20_65 : entry false policyW748k20h20 20 20 91184 89981 5 1999 101483 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_66 : entry false policyW748k20h20 20 20 89981 89326 5 1999 101483 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_67 : entry false policyW748k20h20 20 20 89326 88582 5 1999 101483 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_68 : entry false policyW748k20h20 20 20 88582 88171 5 1999 101483 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_69 : entry false policyW748k20h20 20 20 88171 87918 5 1999 101483 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_71 : entry false policyW748k20h20 20 20 87918 85519 5 1999 101483 148148 = true := by
  decide +kernel

private theorem partW748k20h20_72 : entry false policyW748k20h20 20 20 85519 84448 5 1999 101483 148148 = true := by
  decide +kernel

private theorem partW748k20h20_73 : entry false policyW748k20h20 20 20 84448 84015 5 1999 101483 148148 = true := by
  decide +kernel

private theorem partW748k20h20_74 : entry false policyW748k20h20 20 20 84015 83613 5 1999 101483 148148 = true := by
  decide +kernel

private theorem partW748k20h20_76 : entry false policyW748k20h20 20 20 83613 82041 5 1999 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_77 : entry false policyW748k20h20 20 20 82041 79779 5 1274259 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_78 : entry false policyW748k20h20 20 20 79779 78276 5 1207121 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_79 : entry false policyW748k20h20 20 20 78276 77436 5 1178065 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_80 : entry false policyW748k20h20 20 20 77436 76963 5 1164021 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_81 : entry false policyW748k20h20 20 20 76963 76724 5 1156611 101483 124815 = true := by
  decide +kernel

private theorem partW748k20h20_83 : entry false policyW748k20h20 20 20 76724 75417 5 1152985 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_84 : entry false policyW748k20h20 20 20 75417 74657 5 1134335 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_85 : entry false policyW748k20h20 20 20 74657 73603 5 1124262 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_86 : entry false policyW748k20h20 20 20 73603 72020 5 1111058 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_87 : entry false policyW748k20h20 20 20 72020 69556 5 1092600 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_88 : entry false policyW748k20h20 20 20 69556 65757 5 1066426 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_89 : entry false policyW748k20h20 20 20 65757 59818 5 1030510 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_90 : entry false policyW748k20h20 20 20 59818 50274 5 981110 101483 113149 = true := by
  decide +kernel

private theorem partW748k20h20_91 : entry false policyW748k20h20 20 20 50274 32550 5 899676 101483 113149 = true := by
  decide +kernel

private theorem chainW748k20h20_92 : ChainAt false policyW748k20h20 20 20 32550 101483 113149 :=
  ChainAt.close (by decide +kernel : min 113149 (Maple.exteriorCost 32550) < 101483)

private theorem partW748k20h20_93 : entry false policyW748k20h20 20 20 76724 75593 5 1152985 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_94 : entry false policyW748k20h20 20 20 75593 74863 5 1136741 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_95 : entry false policyW748k20h20 20 20 74863 74019 5 1126942 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_96 : entry false policyW748k20h20 20 20 74019 72762 5 1116172 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_97 : entry false policyW748k20h20 20 20 72762 70695 5 1101068 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_98 : entry false policyW748k20h20 20 20 70695 67470 5 1078188 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_99 : entry false policyW748k20h20 20 20 67470 62372 5 1046142 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_100 : entry false policyW748k20h20 20 20 62372 53984 5 1001796 113149 124815 = true := by
  decide +kernel

private theorem partW748k20h20_101 : entry false policyW748k20h20 20 20 53984 37574 5 932180 113149 124815 = true := by
  decide +kernel

private theorem chainW748k20h20_102 : ChainAt false policyW748k20h20 20 20 37574 113149 124815 :=
  ChainAt.close (by decide +kernel : min 124815 (Maple.exteriorCost 37574) < 113149)

private theorem chainW748k20h20_82 : ChainAt false policyW748k20h20 20 20 76724 101483 124815 :=
  ChainAt.split (mid:=113149) (ChainAt.cons partW748k20h20_83 (ChainAt.cons partW748k20h20_84 (ChainAt.cons partW748k20h20_85 (ChainAt.cons partW748k20h20_86 (ChainAt.cons partW748k20h20_87 (ChainAt.cons partW748k20h20_88 (ChainAt.cons partW748k20h20_89 (ChainAt.cons partW748k20h20_90 (ChainAt.cons partW748k20h20_91 (chainW748k20h20_92)))))))))) (ChainAt.cons partW748k20h20_93 (ChainAt.cons partW748k20h20_94 (ChainAt.cons partW748k20h20_95 (ChainAt.cons partW748k20h20_96 (ChainAt.cons partW748k20h20_97 (ChainAt.cons partW748k20h20_98 (ChainAt.cons partW748k20h20_99 (ChainAt.cons partW748k20h20_100 (ChainAt.cons partW748k20h20_101 (chainW748k20h20_102))))))))))

private theorem chainW748k20h20_81 : ChainAt false policyW748k20h20 20 20 76963 101483 124815 :=
  ChainAt.cons partW748k20h20_81 (chainW748k20h20_82)

private theorem partW748k20h20_103 : entry false policyW748k20h20 20 20 83613 82502 5 1999 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_104 : entry false policyW748k20h20 20 20 82502 80545 5 1303921 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_105 : entry false policyW748k20h20 20 20 80545 79029 5 1224963 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_106 : entry false policyW748k20h20 20 20 79029 78094 5 1191859 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_107 : entry false policyW748k20h20 20 20 78094 77507 5 1174915 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_108 : entry false policyW748k20h20 20 20 77507 77156 5 1165163 124815 148148 = true := by
  decide +kernel

private theorem partW748k20h20_110 : entry false policyW748k20h20 20 20 77156 76004 5 1159595 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_111 : entry false policyW748k20h20 20 20 76004 75184 5 1142481 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_112 : entry false policyW748k20h20 20 20 75184 74584 5 1131192 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_113 : entry false policyW748k20h20 20 20 74584 73653 5 1123320 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_114 : entry false policyW748k20h20 20 20 73653 72166 5 1111666 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_115 : entry false policyW748k20h20 20 20 72166 69592 5 1094242 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_116 : entry false policyW748k20h20 20 20 69592 65428 5 1066788 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_117 : entry false policyW748k20h20 20 20 65428 58514 5 1027600 124815 136481 = true := by
  decide +kernel

private theorem partW748k20h20_118 : entry false policyW748k20h20 20 20 58514 44576 5 970388 124815 136481 = true := by
  decide +kernel

private theorem chainW748k20h20_119 : ChainAt false policyW748k20h20 20 20 44576 124815 136481 :=
  ChainAt.close (by decide +kernel : min 136481 (Maple.exteriorCost 44576) < 124815)

private theorem partW748k20h20_120 : entry false policyW748k20h20 20 20 77156 75859 5 1159595 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_121 : entry false policyW748k20h20 20 20 75859 74900 5 1140437 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_122 : entry false policyW748k20h20 20 20 74900 73974 5 1127428 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_123 : entry false policyW748k20h20 20 20 73974 72537 5 1115614 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_124 : entry false policyW748k20h20 20 20 72537 69750 5 1098468 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_125 : entry false policyW748k20h20 20 20 69750 65053 5 1068392 136481 148148 = true := by
  decide +kernel

private theorem partW748k20h20_126 : entry false policyW748k20h20 20 20 65053 56062 5 1024316 136481 148148 = true := by
  decide +kernel

private theorem chainW748k20h20_127 : ChainAt false policyW748k20h20 20 20 56062 136481 148148 :=
  ChainAt.close (by decide +kernel : min 148148 (Maple.exteriorCost 56062) < 136481)

private theorem chainW748k20h20_109 : ChainAt false policyW748k20h20 20 20 77156 124815 148148 :=
  ChainAt.split (mid:=136481) (ChainAt.cons partW748k20h20_110 (ChainAt.cons partW748k20h20_111 (ChainAt.cons partW748k20h20_112 (ChainAt.cons partW748k20h20_113 (ChainAt.cons partW748k20h20_114 (ChainAt.cons partW748k20h20_115 (ChainAt.cons partW748k20h20_116 (ChainAt.cons partW748k20h20_117 (ChainAt.cons partW748k20h20_118 (chainW748k20h20_119)))))))))) (ChainAt.cons partW748k20h20_120 (ChainAt.cons partW748k20h20_121 (ChainAt.cons partW748k20h20_122 (ChainAt.cons partW748k20h20_123 (ChainAt.cons partW748k20h20_124 (ChainAt.cons partW748k20h20_125 (ChainAt.cons partW748k20h20_126 (chainW748k20h20_127))))))))

private theorem chainW748k20h20_108 : ChainAt false policyW748k20h20 20 20 77507 124815 148148 :=
  ChainAt.cons partW748k20h20_108 (chainW748k20h20_109)

private theorem chainW748k20h20_75 : ChainAt false policyW748k20h20 20 20 83613 101483 148148 :=
  ChainAt.split (mid:=124815) (ChainAt.cons partW748k20h20_76 (ChainAt.cons partW748k20h20_77 (ChainAt.cons partW748k20h20_78 (ChainAt.cons partW748k20h20_79 (ChainAt.cons partW748k20h20_80 (chainW748k20h20_81)))))) (ChainAt.cons partW748k20h20_103 (ChainAt.cons partW748k20h20_104 (ChainAt.cons partW748k20h20_105 (ChainAt.cons partW748k20h20_106 (ChainAt.cons partW748k20h20_107 (chainW748k20h20_108))))))

private theorem partW748k20h20_128 : entry false policyW748k20h20 20 20 87918 86081 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_129 : entry false policyW748k20h20 20 20 86081 84903 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_130 : entry false policyW748k20h20 20 20 84903 84088 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_131 : entry false policyW748k20h20 20 20 84088 83367 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_132 : entry false policyW748k20h20 20 20 83367 82900 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_133 : entry false policyW748k20h20 20 20 82900 82577 5 1999 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_134 : entry false policyW748k20h20 20 20 82577 80990 5 1312977 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_135 : entry false policyW748k20h20 20 20 80990 79284 5 1236875 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_136 : entry false policyW748k20h20 20 20 79284 77814 5 1196853 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_137 : entry false policyW748k20h20 20 20 77814 76557 5 1170189 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_138 : entry false policyW748k20h20 20 20 76557 75412 5 1150493 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_139 : entry false policyW748k20h20 20 20 75412 74260 5 1134267 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_140 : entry false policyW748k20h20 20 20 74260 72377 5 1119192 148148 1000000 = true := by
  decide +kernel

private theorem partW748k20h20_141 : entry false policyW748k20h20 20 20 72377 68426 5 1096636 148148 1000000 = true := by
  decide +kernel

private theorem chainW748k20h20_142 : ChainAt false policyW748k20h20 20 20 68426 148148 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 68426) < 148148)

private theorem chainW748k20h20_138 : ChainAt false policyW748k20h20 20 20 76557 148148 1000000 :=
  ChainAt.cons partW748k20h20_138 (ChainAt.cons partW748k20h20_139 (ChainAt.cons partW748k20h20_140 (ChainAt.cons partW748k20h20_141 (chainW748k20h20_142))))

private theorem chainW748k20h20_70 : ChainAt false policyW748k20h20 20 20 87918 101483 1000000 :=
  ChainAt.split (mid:=148148) (ChainAt.cons partW748k20h20_71 (ChainAt.cons partW748k20h20_72 (ChainAt.cons partW748k20h20_73 (ChainAt.cons partW748k20h20_74 (chainW748k20h20_75))))) (ChainAt.cons partW748k20h20_128 (ChainAt.cons partW748k20h20_129 (ChainAt.cons partW748k20h20_130 (ChainAt.cons partW748k20h20_131 (ChainAt.cons partW748k20h20_132 (ChainAt.cons partW748k20h20_133 (ChainAt.cons partW748k20h20_134 (ChainAt.cons partW748k20h20_135 (ChainAt.cons partW748k20h20_136 (ChainAt.cons partW748k20h20_137 (chainW748k20h20_138)))))))))))

private theorem chainW748k20h20_67 : ChainAt false policyW748k20h20 20 20 89326 101483 1000000 :=
  ChainAt.cons partW748k20h20_67 (ChainAt.cons partW748k20h20_68 (ChainAt.cons partW748k20h20_69 (chainW748k20h20_70)))

private theorem chainW748k20h20_10 : ChainAt false policyW748k20h20 20 20 91184 0 1000000 :=
  ChainAt.split (mid:=101483) (ChainAt.cons partW748k20h20_11 (ChainAt.cons partW748k20h20_12 (chainW748k20h20_13))) (ChainAt.cons partW748k20h20_65 (ChainAt.cons partW748k20h20_66 (chainW748k20h20_67)))

private theorem coverW748k20h20 : Covers false policyW748k20h20 20 20 :=
  ChainAt.cons partW748k20h20_0 (ChainAt.cons partW748k20h20_1 (ChainAt.cons partW748k20h20_2 (ChainAt.cons partW748k20h20_3 (ChainAt.cons partW748k20h20_4 (ChainAt.cons partW748k20h20_5 (ChainAt.cons partW748k20h20_6 (ChainAt.cons partW748k20h20_7 (ChainAt.cons partW748k20h20_8 (ChainAt.cons partW748k20h20_9 (chainW748k20h20_10))))))))))

theorem rangeW748k20h20 : Section false 748 754 20 20 :=
  section_of (p:=9050) (u:=98729) (P:=43592) coverW748k20h20 tollW748k20h20 gainW748k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
