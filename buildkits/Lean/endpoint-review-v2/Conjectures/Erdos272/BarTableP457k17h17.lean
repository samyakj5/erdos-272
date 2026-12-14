module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 457 to 462, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP457k17h17 : Mid.Policy := ⟨457, 462, 36, 17, 12678, 100819, false⟩

private theorem gainP457k17h17 : WorstPoint.Gram.checkGain false 17 32586 457 6 = true := by
  decide +kernel

private theorem tollP457k17h17 : WorstPoint.crestToll policyP457k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP457k17h17_1 : entry false policyP457k17h17 17 17 254000 241254 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP457k17h17_2 : entry false policyP457k17h17 17 17 241254 238466 4 6255975961 0 500000 = true := by
  decide +kernel

private theorem partP457k17h17_3 : entry false policyP457k17h17 17 17 238466 236987 4 6053964373 0 500000 = true := by
  decide +kernel

private theorem partP457k17h17_5 : entry false policyP457k17h17 17 17 236987 222216 4 5855958109 0 250000 = true := by
  decide +kernel

private theorem partP457k17h17_6 : entry false policyP457k17h17 17 17 222216 210840 4 5653896245 0 250000 = true := by
  decide +kernel

private theorem partP457k17h17_7 : entry false policyP457k17h17 17 17 210840 205117 4 5453847147 0 250000 = true := by
  decide +kernel

private theorem partP457k17h17_8 : entry false policyP457k17h17 17 17 205117 203038 4 5453822047 0 250000 = true := by
  decide +kernel

private theorem partP457k17h17_9 : entry false policyP457k17h17 17 17 203038 201601 4 5453812843 0 250000 = true := by
  decide +kernel

private theorem partP457k17h17_11 : entry false policyP457k17h17 17 17 201601 190484 4 5251806253 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_12 : entry false policyP457k17h17 17 17 190484 182096 4 5251756031 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_13 : entry false policyP457k17h17 17 17 182096 174765 4 5051716961 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_14 : entry false policyP457k17h17 17 17 174765 169065 4 5053682251 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_15 : entry false policyP457k17h17 17 17 169065 163926 4 4851654553 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_16 : entry false policyP457k17h17 17 17 163926 160624 4 4851629363 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_17 : entry false policyP457k17h17 17 17 160624 158370 4 4851612969 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_18 : entry false policyP457k17h17 17 17 158370 156438 4 4851601681 0 125000 = true := by
  decide +kernel

private theorem partP457k17h17_20 : entry false policyP457k17h17 17 17 156438 147444 4 4851591941 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_21 : entry false policyP457k17h17 17 17 147444 139968 4 4651545589 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_22 : entry false policyP457k17h17 17 17 139968 134949 4 4653506145 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_23 : entry false policyP457k17h17 17 17 134949 130753 5 4653479071 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_24 : entry false policyP457k17h17 17 17 130753 128723 5 4653456045 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_25 : entry false policyP457k17h17 17 17 128723 127411 5 4673444793 0 62500 = true := by
  decide +kernel

private theorem partP457k17h17_27 : entry false policyP457k17h17 17 17 127411 120679 5 4673437461 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_28 : entry false policyP457k17h17 17 17 120679 113935 5 4673399229 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_29 : entry false policyP457k17h17 17 17 113935 107832 5 4673359845 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_30 : entry false policyP457k17h17 17 17 107832 102699 5 4673323185 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_31 : entry false policyP457k17h17 17 17 102699 95694 5 560677847544 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_32 : entry false policyP457k17h17 17 17 95694 85916 5 587457829834 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_33 : entry false policyP457k17h17 17 17 85916 72904 4 675733853190 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_34 : entry false policyP457k17h17 17 17 72904 55521 4 728723813752 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_35 : entry false policyP457k17h17 17 17 55521 32899 4 801861749376 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_36 : entry false policyP457k17h17 17 17 32899 2583 4 730524 0 31250 = true := by
  decide +kernel

private theorem partP457k17h17_37 : entry false policyP457k17h17 17 17 2583 0 2 208294 0 31250 = true := by
  decide +kernel

private theorem chainP457k17h17_27 : ChainAt false policyP457k17h17 17 17 127411 0 31250 :=
  ChainAt.cons partP457k17h17_27 (ChainAt.cons partP457k17h17_28 (ChainAt.cons partP457k17h17_29 (ChainAt.cons partP457k17h17_30 (ChainAt.cons partP457k17h17_31 (ChainAt.cons partP457k17h17_32 (ChainAt.cons partP457k17h17_33 (ChainAt.cons partP457k17h17_34 (ChainAt.cons partP457k17h17_35 (ChainAt.cons partP457k17h17_36 (ChainAt.endAt partP457k17h17_37))))))))))

private theorem partP457k17h17_38 : entry false policyP457k17h17 17 17 127411 117358 5 4873411211 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_39 : entry false policyP457k17h17 17 17 117358 109146 5 4875349731 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_40 : entry false policyP457k17h17 17 17 109146 101817 5 4875297219 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_41 : entry false policyP457k17h17 17 17 101817 95100 5 448435691936 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_42 : entry false policyP457k17h17 17 17 95100 86000 5 473755670638 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_43 : entry false policyP457k17h17 17 17 86000 73806 5 508551639022 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_44 : entry false policyP457k17h17 17 17 73806 57939 5 556113590464 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_45 : entry false policyP457k17h17 17 17 57939 37755 5 619727512412 31250 62500 = true := by
  decide +kernel

private theorem partP457k17h17_46 : entry false policyP457k17h17 17 17 37755 11483 4 665820 31250 62500 = true := by
  decide +kernel

private theorem chainP457k17h17_47 : ChainAt false policyP457k17h17 17 17 11483 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 11483) < 31250)

private theorem chainP457k17h17_38 : ChainAt false policyP457k17h17 17 17 127411 31250 62500 :=
  ChainAt.cons partP457k17h17_38 (ChainAt.cons partP457k17h17_39 (ChainAt.cons partP457k17h17_40 (ChainAt.cons partP457k17h17_41 (ChainAt.cons partP457k17h17_42 (ChainAt.cons partP457k17h17_43 (ChainAt.cons partP457k17h17_44 (ChainAt.cons partP457k17h17_45 (ChainAt.cons partP457k17h17_46 (chainP457k17h17_47)))))))))

private theorem chainP457k17h17_26 : ChainAt false policyP457k17h17 17 17 127411 0 62500 :=
  ChainAt.split (mid:=31250) (chainP457k17h17_27) (chainP457k17h17_38)

private theorem partP457k17h17_48 : entry false policyP457k17h17 17 17 156438 143430 4 4853555641 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_49 : entry false policyP457k17h17 17 17 143430 134721 4 4853480405 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_50 : entry false policyP457k17h17 17 17 134721 125311 5 4853427587 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_51 : entry false policyP457k17h17 17 17 125311 117262 5 4873368001 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_52 : entry false policyP457k17h17 17 17 117262 111207 5 4873314627 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_53 : entry false policyP457k17h17 17 17 111207 106612 5 4875272829 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_54 : entry false policyP457k17h17 17 17 106612 102569 5 4875240053 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_55 : entry false policyP457k17h17 17 17 102569 99126 5 4875210389 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_56 : entry false policyP457k17h17 17 17 99126 96492 5 4875184467 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_57 : entry false policyP457k17h17 17 17 96492 94607 5 4875164195 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_58 : entry false policyP457k17h17 17 17 94607 93206 5 5075149639 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_59 : entry false policyP457k17h17 17 17 93206 91628 5 366365499820 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_60 : entry false policyP457k17h17 17 17 91628 89454 5 372291493086 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_61 : entry false policyP457k17h17 17 17 89454 86928 5 380481483564 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_62 : entry false policyP457k17h17 17 17 86928 83665 5 390037472126 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_63 : entry false policyP457k17h17 17 17 83665 79650 5 402445456710 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_64 : entry false policyP457k17h17 17 17 79650 74745 5 417813436646 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_65 : entry false policyP457k17h17 17 17 74745 68642 5 973532 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_66 : entry false policyP457k17h17 17 17 68642 60043 5 913516 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_67 : entry false policyP457k17h17 17 17 60043 48003 5 820156 62500 125000 = true := by
  decide +kernel

private theorem partP457k17h17_68 : entry false policyP457k17h17 17 17 48003 27349 5 662610 62500 125000 = true := by
  decide +kernel

private theorem chainP457k17h17_69 : ChainAt false policyP457k17h17 17 17 27349 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 27349) < 62500)

private theorem chainP457k17h17_55 : ChainAt false policyP457k17h17 17 17 102569 62500 125000 :=
  ChainAt.cons partP457k17h17_55 (ChainAt.cons partP457k17h17_56 (ChainAt.cons partP457k17h17_57 (ChainAt.cons partP457k17h17_58 (ChainAt.cons partP457k17h17_59 (ChainAt.cons partP457k17h17_60 (ChainAt.cons partP457k17h17_61 (ChainAt.cons partP457k17h17_62 (ChainAt.cons partP457k17h17_63 (ChainAt.cons partP457k17h17_64 (ChainAt.cons partP457k17h17_65 (ChainAt.cons partP457k17h17_66 (ChainAt.cons partP457k17h17_67 (ChainAt.cons partP457k17h17_68 (chainP457k17h17_69))))))))))))))

private theorem chainP457k17h17_19 : ChainAt false policyP457k17h17 17 17 156438 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP457k17h17_20 (ChainAt.cons partP457k17h17_21 (ChainAt.cons partP457k17h17_22 (ChainAt.cons partP457k17h17_23 (ChainAt.cons partP457k17h17_24 (ChainAt.cons partP457k17h17_25 (chainP457k17h17_26))))))) (ChainAt.cons partP457k17h17_48 (ChainAt.cons partP457k17h17_49 (ChainAt.cons partP457k17h17_50 (ChainAt.cons partP457k17h17_51 (ChainAt.cons partP457k17h17_52 (ChainAt.cons partP457k17h17_53 (ChainAt.cons partP457k17h17_54 (chainP457k17h17_55))))))))

private theorem chainP457k17h17_13 : ChainAt false policyP457k17h17 17 17 182096 0 125000 :=
  ChainAt.cons partP457k17h17_13 (ChainAt.cons partP457k17h17_14 (ChainAt.cons partP457k17h17_15 (ChainAt.cons partP457k17h17_16 (ChainAt.cons partP457k17h17_17 (ChainAt.cons partP457k17h17_18 (chainP457k17h17_19))))))

private theorem partP457k17h17_70 : entry false policyP457k17h17 17 17 201601 184656 4 5453773105 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_71 : entry false policyP457k17h17 17 17 184656 171239 4 5253680463 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_72 : entry false policyP457k17h17 17 17 171239 161357 4 5053602561 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_73 : entry false policyP457k17h17 17 17 161357 153689 4 5053542323 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_74 : entry false policyP457k17h17 17 17 153689 146172 4 5053493555 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_75 : entry false policyP457k17h17 17 17 146172 137725 4 5053443799 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_76 : entry false policyP457k17h17 17 17 137725 131216 4 5053385265 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_77 : entry false policyP457k17h17 17 17 131216 126065 5 5053337995 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_78 : entry false policyP457k17h17 17 17 126065 121912 5 5055299065 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_79 : entry false policyP457k17h17 17 17 121912 118946 5 5075266601 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_80 : entry false policyP457k17h17 17 17 118946 116554 5 5075242743 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_81 : entry false policyP457k17h17 17 17 116554 114715 5 5275223273 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_82 : entry false policyP457k17h17 17 17 114715 112905 5 5275207873 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_83 : entry false policyP457k17h17 17 17 112905 111377 5 5275192467 125000 250000 = true := by
  decide +kernel

private theorem partP457k17h17_85 : entry false policyP457k17h17 17 17 111377 104330 5 5075179061 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_86 : entry false policyP457k17h17 17 17 104330 98329 5 5075115517 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_87 : entry false policyP457k17h17 17 17 98329 94025 5 5075057425 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_88 : entry false policyP457k17h17 17 17 94025 90601 5 5075013003 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_89 : entry false policyP457k17h17 17 17 90601 88149 5 5094975719 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_90 : entry false policyP457k17h17 17 17 88149 86294 5 5094947761 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_91 : entry false policyP457k17h17 17 17 86294 84488 5 920736 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_92 : entry false policyP457k17h17 17 17 84488 81758 5 898668 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_93 : entry false policyP457k17h17 17 17 81758 77182 5 863794 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_94 : entry false policyP457k17h17 17 17 77182 69510 5 800356 125000 187500 = true := by
  decide +kernel

private theorem partP457k17h17_95 : entry false policyP457k17h17 17 17 69510 55704 5 229764902688 125000 187500 = true := by
  decide +kernel

private theorem chainP457k17h17_96 : ChainAt false policyP457k17h17 17 17 55704 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 55704) < 125000)

private theorem chainP457k17h17_86 : ChainAt false policyP457k17h17 17 17 104330 125000 187500 :=
  ChainAt.cons partP457k17h17_86 (ChainAt.cons partP457k17h17_87 (ChainAt.cons partP457k17h17_88 (ChainAt.cons partP457k17h17_89 (ChainAt.cons partP457k17h17_90 (ChainAt.cons partP457k17h17_91 (ChainAt.cons partP457k17h17_92 (ChainAt.cons partP457k17h17_93 (ChainAt.cons partP457k17h17_94 (ChainAt.cons partP457k17h17_95 (chainP457k17h17_96))))))))))

private theorem partP457k17h17_97 : entry false policyP457k17h17 17 17 111377 100118 5 5275035397 187500 250000 = true := by
  decide +kernel

private theorem partP457k17h17_98 : entry false policyP457k17h17 17 17 100118 88053 5 5274877733 187500 250000 = true := by
  decide +kernel

private theorem partP457k17h17_99 : entry false policyP457k17h17 17 17 88053 73404 5 602426 187500 250000 = true := by
  decide +kernel

private theorem chainP457k17h17_100 : ChainAt false policyP457k17h17 17 17 73404 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 73404) < 187500)

private theorem chainP457k17h17_98 : ChainAt false policyP457k17h17 17 17 100118 187500 250000 :=
  ChainAt.cons partP457k17h17_98 (ChainAt.cons partP457k17h17_99 (chainP457k17h17_100))

private theorem chainP457k17h17_84 : ChainAt false policyP457k17h17 17 17 111377 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP457k17h17_85 (chainP457k17h17_86)) (ChainAt.cons partP457k17h17_97 (chainP457k17h17_98))

private theorem chainP457k17h17_72 : ChainAt false policyP457k17h17 17 17 171239 125000 250000 :=
  ChainAt.cons partP457k17h17_72 (ChainAt.cons partP457k17h17_73 (ChainAt.cons partP457k17h17_74 (ChainAt.cons partP457k17h17_75 (ChainAt.cons partP457k17h17_76 (ChainAt.cons partP457k17h17_77 (ChainAt.cons partP457k17h17_78 (ChainAt.cons partP457k17h17_79 (ChainAt.cons partP457k17h17_80 (ChainAt.cons partP457k17h17_81 (ChainAt.cons partP457k17h17_82 (ChainAt.cons partP457k17h17_83 (chainP457k17h17_84))))))))))))

private theorem chainP457k17h17_10 : ChainAt false policyP457k17h17 17 17 201601 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP457k17h17_11 (ChainAt.cons partP457k17h17_12 (chainP457k17h17_13))) (ChainAt.cons partP457k17h17_70 (ChainAt.cons partP457k17h17_71 (chainP457k17h17_72)))

private theorem partP457k17h17_101 : entry false policyP457k17h17 17 17 236987 216075 4 1933915 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_102 : entry false policyP457k17h17 17 17 216075 200653 4 5653817253 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_103 : entry false policyP457k17h17 17 17 200653 188736 4 5651719141 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_104 : entry false policyP457k17h17 17 17 188736 181393 4 5453637297 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_105 : entry false policyP457k17h17 17 17 181393 171205 4 5453583901 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_106 : entry false policyP457k17h17 17 17 171205 155418 4 5253504879 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_107 : entry false policyP457k17h17 17 17 155418 139722 4 5255368561 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_108 : entry false policyP457k17h17 17 17 139722 123084 5 5255207071 250000 500000 = true := by
  decide +kernel

private theorem partP457k17h17_109 : entry false policyP457k17h17 17 17 123084 107140 5 973343 250000 500000 = true := by
  decide +kernel

private theorem chainP457k17h17_110 : ChainAt false policyP457k17h17 17 17 107140 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107140) < 250000)

private theorem chainP457k17h17_109 : ChainAt false policyP457k17h17 17 17 123084 250000 500000 :=
  ChainAt.cons partP457k17h17_109 (chainP457k17h17_110)

private theorem chainP457k17h17_4 : ChainAt false policyP457k17h17 17 17 236987 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP457k17h17_5 (ChainAt.cons partP457k17h17_6 (ChainAt.cons partP457k17h17_7 (ChainAt.cons partP457k17h17_8 (ChainAt.cons partP457k17h17_9 (chainP457k17h17_10)))))) (ChainAt.cons partP457k17h17_101 (ChainAt.cons partP457k17h17_102 (ChainAt.cons partP457k17h17_103 (ChainAt.cons partP457k17h17_104 (ChainAt.cons partP457k17h17_105 (ChainAt.cons partP457k17h17_106 (ChainAt.cons partP457k17h17_107 (ChainAt.cons partP457k17h17_108 (chainP457k17h17_109)))))))))

private theorem partP457k17h17_111 : entry false policyP457k17h17 17 17 254000 222729 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP457k17h17_112 : entry false policyP457k17h17 17 17 222729 186874 4 1755777 500000 1000000 = true := by
  decide +kernel

private theorem chainP457k17h17_113 : ChainAt false policyP457k17h17 17 17 186874 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186874) < 500000)

private theorem chainP457k17h17_0 : ChainAt false policyP457k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP457k17h17_1 (ChainAt.cons partP457k17h17_2 (ChainAt.cons partP457k17h17_3 (chainP457k17h17_4)))) (ChainAt.cons partP457k17h17_111 (ChainAt.cons partP457k17h17_112 (chainP457k17h17_113)))

private theorem coverP457k17h17 : Covers false policyP457k17h17 17 17 :=
  chainP457k17h17_0

theorem rangeP457k17h17 : Section false 457 462 17 17 :=
  section_of (N:=457) (M:=462) (k:=17) (H:=17) (p:=12678) (u:=100819) (P:=32586) coverP457k17h17 tollP457k17h17 gainP457k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
