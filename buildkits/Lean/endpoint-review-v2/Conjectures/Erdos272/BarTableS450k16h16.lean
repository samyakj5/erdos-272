module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 462, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k16h16 : Mid.Policy := ⟨450, 462, 36, 16, 13063, 104029, false⟩

private theorem gainS450k16h16 : WorstPoint.Gram.checkGain true 16 38518 450 13 = true := by
  decide +kernel

private theorem tollS450k16h16 : WorstPoint.crestToll policyS450k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k16h16_1 : entry true policyS450k16h16 16 16 254000 243983 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partS450k16h16_2 : entry true policyS450k16h16 16 16 243983 240749 4 6053986839 0 500000 = true := by
  decide +kernel

private theorem partS450k16h16_4 : entry true policyS450k16h16 16 16 240749 224613 4 5855973503 0 250000 = true := by
  decide +kernel

private theorem partS450k16h16_5 : entry true policyS450k16h16 16 16 224613 213728 4 5651906387 0 250000 = true := by
  decide +kernel

private theorem partS450k16h16_6 : entry true policyS450k16h16 16 16 213728 207257 4 5453859683 0 250000 = true := by
  decide +kernel

private theorem partS450k16h16_7 : entry true policyS450k16h16 16 16 207257 205025 4 5453831473 0 250000 = true := by
  decide +kernel

private theorem partS450k16h16_8 : entry true policyS450k16h16 16 16 205025 203540 4 5453821641 0 250000 = true := by
  decide +kernel

private theorem partS450k16h16_10 : entry true policyS450k16h16 16 16 203540 191889 4 5251814869 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_11 : entry true policyS450k16h16 16 16 191889 184030 4 5051762257 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_12 : entry true policyS450k16h16 16 16 184030 176884 4 5051726001 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_13 : entry true policyS450k16h16 16 16 176884 171742 4 5051692355 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_14 : entry true policyS450k16h16 16 16 171742 167885 4 5051667723 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_15 : entry true policyS450k16h16 16 16 167885 163315 4 4851648803 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_16 : entry true policyS450k16h16 16 16 163315 160225 4 4851626343 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_17 : entry true policyS450k16h16 16 16 160225 158105 4 4851610977 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_18 : entry true policyS450k16h16 16 16 158105 156529 4 4851600349 0 125000 = true := by
  decide +kernel

private theorem partS450k16h16_20 : entry true policyS450k16h16 16 16 156529 146558 4 4651592201 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_21 : entry true policyS450k16h16 16 16 146558 138903 4 4651540967 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_22 : entry true policyS450k16h16 16 16 138903 134038 4 4653500441 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_23 : entry true policyS450k16h16 16 16 134038 131365 4 4653474103 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_24 : entry true policyS450k16h16 16 16 131365 128331 5 4653459427 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_25 : entry true policyS450k16h16 16 16 128331 126520 5 4673442607 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_26 : entry true policyS450k16h16 16 16 126520 125127 5 4673432459 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_27 : entry true policyS450k16h16 16 16 125127 123731 5 4673424605 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_28 : entry true policyS450k16h16 16 16 123731 120523 5 4673416691 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_29 : entry true policyS450k16h16 16 16 120523 117264 5 4673398331 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_30 : entry true policyS450k16h16 16 16 117264 113277 5 4673379427 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_31 : entry true policyS450k16h16 16 16 113277 109786 5 4673355939 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_32 : entry true policyS450k16h16 16 16 109786 106434 5 4673335033 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_33 : entry true policyS450k16h16 16 16 106434 103801 5 4673314643 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_34 : entry true policyS450k16h16 16 16 103801 101684 5 4673298401 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_35 : entry true policyS450k16h16 16 16 101684 99323 5 557223837740 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_36 : entry true policyS450k16h16 16 16 99323 96173 5 566195831818 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_37 : entry true policyS450k16h16 16 16 96173 91736 5 578227823698 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_38 : entry true policyS450k16h16 16 16 91736 85597 5 595293811812 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_39 : entry true policyS450k16h16 16 16 85597 77422 5 619141794420 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_40 : entry true policyS450k16h16 16 16 77422 66905 5 651335769328 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_41 : entry true policyS450k16h16 16 16 66905 53575 5 693525733166 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_42 : entry true policyS450k16h16 16 16 53575 36846 4 930852 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_43 : entry true policyS450k16h16 16 16 36846 11308 4 772814 0 62500 = true := by
  decide +kernel

private theorem partS450k16h16_44 : entry true policyS450k16h16 16 16 11308 0 2 430358 0 62500 = true := by
  decide +kernel

private theorem chainS450k16h16_41 : ChainAt true policyS450k16h16 16 16 66905 0 62500 :=
  ChainAt.cons partS450k16h16_41 (ChainAt.cons partS450k16h16_42 (ChainAt.cons partS450k16h16_43 (ChainAt.endAt partS450k16h16_44)))

private theorem chainS450k16h16_27 : ChainAt true policyS450k16h16 16 16 125127 0 62500 :=
  ChainAt.cons partS450k16h16_27 (ChainAt.cons partS450k16h16_28 (ChainAt.cons partS450k16h16_29 (ChainAt.cons partS450k16h16_30 (ChainAt.cons partS450k16h16_31 (ChainAt.cons partS450k16h16_32 (ChainAt.cons partS450k16h16_33 (ChainAt.cons partS450k16h16_34 (ChainAt.cons partS450k16h16_35 (ChainAt.cons partS450k16h16_36 (ChainAt.cons partS450k16h16_37 (ChainAt.cons partS450k16h16_38 (ChainAt.cons partS450k16h16_39 (ChainAt.cons partS450k16h16_40 (chainS450k16h16_41))))))))))))))

private theorem partS450k16h16_45 : entry true policyS450k16h16 16 16 156529 143556 4 4853556153 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_46 : entry true policyS450k16h16 16 16 143556 134268 4 4853481153 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_47 : entry true policyS450k16h16 16 16 134268 124174 5 4853424781 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_48 : entry true policyS450k16h16 16 16 124174 115799 5 4873360601 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_49 : entry true policyS450k16h16 16 16 115799 109340 5 4873304665 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_50 : entry true policyS450k16h16 16 16 109340 104061 5 4873259625 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_51 : entry true policyS450k16h16 16 16 104061 99208 5 4875221431 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_52 : entry true policyS450k16h16 16 16 99208 95348 5 4875185091 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_53 : entry true policyS450k16h16 16 16 95348 92676 5 4875155265 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_54 : entry true policyS450k16h16 16 16 92676 89670 5 361141490362 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_55 : entry true policyS450k16h16 16 16 89670 85748 5 372415477272 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_56 : entry true policyS450k16h16 16 16 85748 80872 5 387213459334 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_57 : entry true policyS450k16h16 16 16 80872 74847 5 405757435522 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_58 : entry true policyS450k16h16 16 16 74847 67265 5 974500 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_59 : entry true policyS450k16h16 16 16 67265 56590 5 899328 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_60 : entry true policyS450k16h16 16 16 56590 40558 5 778896 62500 125000 = true := by
  decide +kernel

private theorem partS450k16h16_61 : entry true policyS450k16h16 16 16 40558 11672 5 535652 62500 125000 = true := by
  decide +kernel

private theorem chainS450k16h16_62 : ChainAt true policyS450k16h16 16 16 11672 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 11672) < 62500)

private theorem chainS450k16h16_52 : ChainAt true policyS450k16h16 16 16 99208 62500 125000 :=
  ChainAt.cons partS450k16h16_52 (ChainAt.cons partS450k16h16_53 (ChainAt.cons partS450k16h16_54 (ChainAt.cons partS450k16h16_55 (ChainAt.cons partS450k16h16_56 (ChainAt.cons partS450k16h16_57 (ChainAt.cons partS450k16h16_58 (ChainAt.cons partS450k16h16_59 (ChainAt.cons partS450k16h16_60 (ChainAt.cons partS450k16h16_61 (chainS450k16h16_62))))))))))

private theorem chainS450k16h16_19 : ChainAt true policyS450k16h16 16 16 156529 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k16h16_20 (ChainAt.cons partS450k16h16_21 (ChainAt.cons partS450k16h16_22 (ChainAt.cons partS450k16h16_23 (ChainAt.cons partS450k16h16_24 (ChainAt.cons partS450k16h16_25 (ChainAt.cons partS450k16h16_26 (chainS450k16h16_27)))))))) (ChainAt.cons partS450k16h16_45 (ChainAt.cons partS450k16h16_46 (ChainAt.cons partS450k16h16_47 (ChainAt.cons partS450k16h16_48 (ChainAt.cons partS450k16h16_49 (ChainAt.cons partS450k16h16_50 (ChainAt.cons partS450k16h16_51 (chainS450k16h16_52))))))))

private theorem chainS450k16h16_13 : ChainAt true policyS450k16h16 16 16 176884 0 125000 :=
  ChainAt.cons partS450k16h16_13 (ChainAt.cons partS450k16h16_14 (ChainAt.cons partS450k16h16_15 (ChainAt.cons partS450k16h16_16 (ChainAt.cons partS450k16h16_17 (ChainAt.cons partS450k16h16_18 (chainS450k16h16_19))))))

private theorem partS450k16h16_63 : entry true policyS450k16h16 16 16 203540 185965 4 5453783327 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_64 : entry true policyS450k16h16 16 16 185965 175042 4 5251687817 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_65 : entry true policyS450k16h16 16 16 175042 164136 4 5053625035 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_66 : entry true policyS450k16h16 16 16 164136 155923 4 5053559545 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_67 : entry true policyS450k16h16 16 16 155923 150223 4 5053507959 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_68 : entry true policyS450k16h16 16 16 150223 141341 4 5053470867 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_69 : entry true policyS450k16h16 16 16 141341 133932 4 5053410687 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_70 : entry true policyS450k16h16 16 16 133932 127877 5 5053357967 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_71 : entry true policyS450k16h16 16 16 127877 122985 5 5055312925 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_72 : entry true policyS450k16h16 16 16 122985 119332 5 5075275093 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_73 : entry true policyS450k16h16 16 16 119332 116080 5 5075245881 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_74 : entry true policyS450k16h16 16 16 116080 113549 5 5275219327 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_75 : entry true policyS450k16h16 16 16 113549 111277 5 5275197977 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_76 : entry true policyS450k16h16 16 16 111277 109346 5 5275178389 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_77 : entry true policyS450k16h16 16 16 109346 108010 5 5275161407 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_78 : entry true policyS450k16h16 16 16 108010 106294 5 5275149467 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_79 : entry true policyS450k16h16 16 16 106294 104313 5 5275133891 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_80 : entry true policyS450k16h16 16 16 104313 102091 5 5275115559 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_81 : entry true policyS450k16h16 16 16 102091 100197 5 5275094515 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_82 : entry true policyS450k16h16 16 16 100197 98341 5 5275076151 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_83 : entry true policyS450k16h16 16 16 98341 96433 5 5275057745 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_84 : entry true policyS450k16h16 16 16 96433 94835 5 5275038369 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_85 : entry true policyS450k16h16 16 16 94835 93153 5 5275021761 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_86 : entry true policyS450k16h16 16 16 93153 90982 5 5275003881 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_87 : entry true policyS450k16h16 16 16 90982 88873 5 5074979945 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_88 : entry true policyS450k16h16 16 16 88873 86842 5 5094956133 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_89 : entry true policyS450k16h16 16 16 86842 84179 5 927290 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_90 : entry true policyS450k16h16 16 16 84179 79899 5 894816 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_91 : entry true policyS450k16h16 16 16 79899 72493 5 838854 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_92 : entry true policyS450k16h16 16 16 72493 59644 5 726582 125000 250000 = true := by
  decide +kernel

private theorem partS450k16h16_93 : entry true policyS450k16h16 16 16 59644 32350 5 260184644816 125000 250000 = true := by
  decide +kernel

private theorem chainS450k16h16_94 : ChainAt true policyS450k16h16 16 16 32350 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 32350) < 125000)

private theorem chainS450k16h16_80 : ChainAt true policyS450k16h16 16 16 104313 125000 250000 :=
  ChainAt.cons partS450k16h16_80 (ChainAt.cons partS450k16h16_81 (ChainAt.cons partS450k16h16_82 (ChainAt.cons partS450k16h16_83 (ChainAt.cons partS450k16h16_84 (ChainAt.cons partS450k16h16_85 (ChainAt.cons partS450k16h16_86 (ChainAt.cons partS450k16h16_87 (ChainAt.cons partS450k16h16_88 (ChainAt.cons partS450k16h16_89 (ChainAt.cons partS450k16h16_90 (ChainAt.cons partS450k16h16_91 (ChainAt.cons partS450k16h16_92 (ChainAt.cons partS450k16h16_93 (chainS450k16h16_94))))))))))))))

private theorem chainS450k16h16_66 : ChainAt true policyS450k16h16 16 16 164136 125000 250000 :=
  ChainAt.cons partS450k16h16_66 (ChainAt.cons partS450k16h16_67 (ChainAt.cons partS450k16h16_68 (ChainAt.cons partS450k16h16_69 (ChainAt.cons partS450k16h16_70 (ChainAt.cons partS450k16h16_71 (ChainAt.cons partS450k16h16_72 (ChainAt.cons partS450k16h16_73 (ChainAt.cons partS450k16h16_74 (ChainAt.cons partS450k16h16_75 (ChainAt.cons partS450k16h16_76 (ChainAt.cons partS450k16h16_77 (ChainAt.cons partS450k16h16_78 (ChainAt.cons partS450k16h16_79 (chainS450k16h16_80))))))))))))))

private theorem chainS450k16h16_9 : ChainAt true policyS450k16h16 16 16 203540 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k16h16_10 (ChainAt.cons partS450k16h16_11 (ChainAt.cons partS450k16h16_12 (chainS450k16h16_13)))) (ChainAt.cons partS450k16h16_63 (ChainAt.cons partS450k16h16_64 (ChainAt.cons partS450k16h16_65 (chainS450k16h16_66))))

private theorem partS450k16h16_95 : entry true policyS450k16h16 16 16 240749 217587 4 1954825 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_96 : entry true policyS450k16h16 16 16 217587 201184 4 5653826477 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_97 : entry true policyS450k16h16 16 16 201184 189564 4 5651722653 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_98 : entry true policyS450k16h16 16 16 189564 182620 4 5453643161 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_99 : entry true policyS450k16h16 16 16 182620 173175 4 5453593007 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_100 : entry true policyS450k16h16 16 16 173175 158094 4 5253520601 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_101 : entry true policyS450k16h16 16 16 158094 142128 4 5253393149 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_102 : entry true policyS450k16h16 16 16 142128 125408 5 5255234167 250000 500000 = true := by
  decide +kernel

private theorem partS450k16h16_103 : entry true policyS450k16h16 16 16 125408 109343 5 1011487 250000 500000 = true := by
  decide +kernel

private theorem chainS450k16h16_104 : ChainAt true policyS450k16h16 16 16 109343 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 109343) < 250000)

private theorem chainS450k16h16_3 : ChainAt true policyS450k16h16 16 16 240749 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k16h16_4 (ChainAt.cons partS450k16h16_5 (ChainAt.cons partS450k16h16_6 (ChainAt.cons partS450k16h16_7 (ChainAt.cons partS450k16h16_8 (chainS450k16h16_9)))))) (ChainAt.cons partS450k16h16_95 (ChainAt.cons partS450k16h16_96 (ChainAt.cons partS450k16h16_97 (ChainAt.cons partS450k16h16_98 (ChainAt.cons partS450k16h16_99 (ChainAt.cons partS450k16h16_100 (ChainAt.cons partS450k16h16_101 (ChainAt.cons partS450k16h16_102 (ChainAt.cons partS450k16h16_103 (chainS450k16h16_104))))))))))

private theorem partS450k16h16_105 : entry true policyS450k16h16 16 16 254000 223865 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k16h16_106 : entry true policyS450k16h16 16 16 223865 188218 4 1767787 500000 1000000 = true := by
  decide +kernel

private theorem partS450k16h16_107 : entry true policyS450k16h16 16 16 188218 140542 5 1112185 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k16h16_108 : ChainAt true policyS450k16h16 16 16 140542 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 140542) < 500000)

private theorem chainS450k16h16_0 : ChainAt true policyS450k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k16h16_1 (ChainAt.cons partS450k16h16_2 (chainS450k16h16_3))) (ChainAt.cons partS450k16h16_105 (ChainAt.cons partS450k16h16_106 (ChainAt.cons partS450k16h16_107 (chainS450k16h16_108))))

private theorem coverS450k16h16 : Covers true policyS450k16h16 16 16 :=
  chainS450k16h16_0

theorem rangeS450k16h16 : Section true 450 462 16 16 :=
  section_of (N:=450) (M:=462) (k:=16) (H:=16) (p:=13063) (u:=104029) (P:=38518) coverS450k16h16 tollS450k16h16 gainS450k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
