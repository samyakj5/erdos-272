module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 453, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k17h17 : Mid.Policy := ⟨450, 453, 36, 17, 12898, 106456, false⟩

private theorem gainL450k17h17 : WorstPoint.Gram.checkGain true 16 38518 450 4 = true := by
  decide +kernel

private theorem tollL450k17h17 : WorstPoint.crestToll policyL450k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k17h17_1 : entry false policyL450k17h17 17 17 254000 245759 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL450k17h17_3 : entry false policyL450k17h17 17 17 245759 230875 4 5855993819 0 250000 = true := by
  decide +kernel

private theorem partL450k17h17_4 : entry false policyL450k17h17 17 17 230875 220604 4 5655932635 0 250000 = true := by
  decide +kernel

private theorem partL450k17h17_5 : entry false policyL450k17h17 17 17 220604 214921 4 5453889195 0 250000 = true := by
  decide +kernel

private theorem partL450k17h17_6 : entry false policyL450k17h17 17 17 214921 212904 4 5455864839 0 250000 = true := by
  decide +kernel

private theorem partL450k17h17_7 : entry false policyL450k17h17 17 17 212904 211449 4 5455856117 0 250000 = true := by
  decide +kernel

private theorem partL450k17h17_9 : entry false policyL450k17h17 17 17 211449 201314 4 5253849597 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_10 : entry false policyL450k17h17 17 17 201314 195319 4 5253804975 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_11 : entry false policyL450k17h17 17 17 195319 190255 4 5051777849 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_12 : entry false policyL450k17h17 17 17 190255 186450 4 5051754781 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_13 : entry false policyL450k17h17 17 17 186450 184107 4 5051737247 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_14 : entry false policyL450k17h17 17 17 184107 181724 4 5051726359 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_15 : entry false policyL450k17h17 17 17 181724 179723 4 5051715215 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_16 : entry false policyL450k17h17 17 17 179723 178238 4 5051705801 0 125000 = true := by
  decide +kernel

private theorem partL450k17h17_18 : entry false policyL450k17h17 17 17 178238 168293 4 4851698581 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_19 : entry false policyL450k17h17 17 17 168293 161315 4 4853650795 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_20 : entry false policyL450k17h17 17 17 161315 156179 4 4653616215 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_21 : entry false policyL450k17h17 17 17 156179 151436 5 4651590431 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_22 : entry false policyL450k17h17 17 17 151436 147960 5 4653566245 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_23 : entry false policyL450k17h17 17 17 147960 144795 5 4653548277 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_24 : entry false policyL450k17h17 17 17 144795 142453 5 4653531731 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_25 : entry false policyL450k17h17 17 17 142453 140808 5 4653519371 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_26 : entry false policyL450k17h17 17 17 140808 139195 5 4653510629 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_27 : entry false policyL450k17h17 17 17 139195 137734 5 4653502007 0 62500 = true := by
  decide +kernel

private theorem partL450k17h17_29 : entry false policyL450k17h17 17 17 137734 131017 5 4673494175 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_30 : entry false policyL450k17h17 17 17 131017 125818 5 4673457525 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_31 : entry false policyL450k17h17 17 17 125818 122542 5 4673428507 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_32 : entry false policyL450k17h17 17 17 122542 118456 4 530335935574 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_33 : entry false policyL450k17h17 17 17 118456 112032 4 545691927388 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_34 : entry false policyL450k17h17 17 17 112032 102401 4 570061913908 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_35 : entry false policyL450k17h17 17 17 102401 88585 4 607139892146 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_36 : entry false policyL450k17h17 17 17 88585 69476 4 661523857052 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_37 : entry false policyL450k17h17 17 17 69476 44188 4 739269798602 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_38 : entry false policyL450k17h17 17 17 44188 11422 4 847257693094 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_39 : entry false policyL450k17h17 17 17 11422 0 2 432496 0 31250 = true := by
  decide +kernel

private theorem partL450k17h17_40 : entry false policyL450k17h17 17 17 137734 128798 5 4873471535 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_41 : entry false policyL450k17h17 17 17 128798 121211 5 4875419475 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_42 : entry false policyL450k17h17 17 17 121211 114973 5 4875373637 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_43 : entry false policyL450k17h17 17 17 114973 106498 5 395665725494 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_44 : entry false policyL450k17h17 17 17 106498 94440 5 426881701806 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_45 : entry false policyL450k17h17 17 17 94440 78022 5 472087664286 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_46 : entry false policyL450k17h17 17 17 78022 57660 4 586259654888 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_47 : entry false policyL450k17h17 17 17 57660 31973 4 669563559538 31250 62500 = true := by
  decide +kernel

private theorem partL450k17h17_48 : entry false policyL450k17h17 17 17 31973 0 4 582742 31250 62500 = true := by
  decide +kernel

private theorem chainL450k17h17_28 : ChainAt false policyL450k17h17 17 17 137734 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL450k17h17_29 (ChainAt.cons partL450k17h17_30 (ChainAt.cons partL450k17h17_31 (ChainAt.cons partL450k17h17_32 (ChainAt.cons partL450k17h17_33 (ChainAt.cons partL450k17h17_34 (ChainAt.cons partL450k17h17_35 (ChainAt.cons partL450k17h17_36 (ChainAt.cons partL450k17h17_37 (ChainAt.cons partL450k17h17_38 (ChainAt.endAt partL450k17h17_39))))))))))) (ChainAt.cons partL450k17h17_40 (ChainAt.cons partL450k17h17_41 (ChainAt.cons partL450k17h17_42 (ChainAt.cons partL450k17h17_43 (ChainAt.cons partL450k17h17_44 (ChainAt.cons partL450k17h17_45 (ChainAt.cons partL450k17h17_46 (ChainAt.cons partL450k17h17_47 (ChainAt.endAt partL450k17h17_48)))))))))

private theorem chainL450k17h17_27 : ChainAt false policyL450k17h17 17 17 139195 0 62500 :=
  ChainAt.cons partL450k17h17_27 (chainL450k17h17_28)

private theorem partL450k17h17_49 : entry false policyL450k17h17 17 17 178238 165124 4 4853673501 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_50 : entry false policyL450k17h17 17 17 165124 154718 4 4853603735 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_51 : entry false policyL450k17h17 17 17 154718 147737 4 4853545923 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_52 : entry false policyL450k17h17 17 17 147737 141841 5 4853505773 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_53 : entry false policyL450k17h17 17 17 141841 136866 5 4853470923 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_54 : entry false policyL450k17h17 17 17 136866 131325 5 4853440795 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_55 : entry false policyL450k17h17 17 17 131325 125928 5 4873406419 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_56 : entry false policyL450k17h17 17 17 125928 121263 5 4873371997 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_57 : entry false policyL450k17h17 17 17 121263 118191 5 4873341453 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_58 : entry false policyL450k17h17 17 17 118191 115265 5 4873320909 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_59 : entry false policyL450k17h17 17 17 115265 113127 5 4875301009 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_60 : entry false policyL450k17h17 17 17 113127 110879 5 4875286247 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_61 : entry false policyL450k17h17 17 17 110879 108664 5 297101562746 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_62 : entry false policyL450k17h17 17 17 108664 105544 5 305159555092 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_63 : entry false policyL450k17h17 17 17 105544 101178 5 316561543980 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_64 : entry false policyL450k17h17 17 17 101178 95148 5 332617527734 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_65 : entry false policyL450k17h17 17 17 95148 87264 5 354991503810 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_66 : entry false policyL450k17h17 17 17 87264 77252 5 384599469506 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_67 : entry false policyL450k17h17 17 17 77252 65145 5 422807419788 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_68 : entry false policyL450k17h17 17 17 65145 48351 5 876958 62500 125000 = true := by
  decide +kernel

private theorem partL450k17h17_69 : entry false policyL450k17h17 17 17 48351 21427 5 667812 62500 125000 = true := by
  decide +kernel

private theorem chainL450k17h17_70 : ChainAt false policyL450k17h17 17 17 21427 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21427) < 62500)

private theorem chainL450k17h17_58 : ChainAt false policyL450k17h17 17 17 118191 62500 125000 :=
  ChainAt.cons partL450k17h17_58 (ChainAt.cons partL450k17h17_59 (ChainAt.cons partL450k17h17_60 (ChainAt.cons partL450k17h17_61 (ChainAt.cons partL450k17h17_62 (ChainAt.cons partL450k17h17_63 (ChainAt.cons partL450k17h17_64 (ChainAt.cons partL450k17h17_65 (ChainAt.cons partL450k17h17_66 (ChainAt.cons partL450k17h17_67 (ChainAt.cons partL450k17h17_68 (ChainAt.cons partL450k17h17_69 (chainL450k17h17_70))))))))))))

private theorem chainL450k17h17_17 : ChainAt false policyL450k17h17 17 17 178238 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k17h17_18 (ChainAt.cons partL450k17h17_19 (ChainAt.cons partL450k17h17_20 (ChainAt.cons partL450k17h17_21 (ChainAt.cons partL450k17h17_22 (ChainAt.cons partL450k17h17_23 (ChainAt.cons partL450k17h17_24 (ChainAt.cons partL450k17h17_25 (ChainAt.cons partL450k17h17_26 (chainL450k17h17_27)))))))))) (ChainAt.cons partL450k17h17_49 (ChainAt.cons partL450k17h17_50 (ChainAt.cons partL450k17h17_51 (ChainAt.cons partL450k17h17_52 (ChainAt.cons partL450k17h17_53 (ChainAt.cons partL450k17h17_54 (ChainAt.cons partL450k17h17_55 (ChainAt.cons partL450k17h17_56 (ChainAt.cons partL450k17h17_57 (chainL450k17h17_58))))))))))

private theorem chainL450k17h17_13 : ChainAt false policyL450k17h17 17 17 186450 0 125000 :=
  ChainAt.cons partL450k17h17_13 (ChainAt.cons partL450k17h17_14 (ChainAt.cons partL450k17h17_15 (ChainAt.cons partL450k17h17_16 (chainL450k17h17_17))))

private theorem partL450k17h17_71 : entry false policyL450k17h17 17 17 211449 197549 4 5253824123 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_72 : entry false policyL450k17h17 17 17 197549 186333 4 5253751323 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_73 : entry false policyL450k17h17 17 17 186333 179842 4 5253689879 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_74 : entry false policyL450k17h17 17 17 179842 172583 4 5053652883 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_75 : entry false policyL450k17h17 17 17 172583 167280 4 5053610545 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_76 : entry false policyL450k17h17 17 17 167280 164011 4 5053578757 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_77 : entry false policyL450k17h17 17 17 164011 160600 4 4853558575 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_78 : entry false policyL450k17h17 17 17 160600 158040 4 4853537391 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_79 : entry false policyL450k17h17 17 17 158040 155628 4 4853521257 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_80 : entry false policyL450k17h17 17 17 155628 153571 4 4853505867 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_81 : entry false policyL450k17h17 17 17 153571 150749 4 4853492589 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_82 : entry false policyL450k17h17 17 17 150749 147445 5 4853474137 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_83 : entry false policyL450k17h17 17 17 147445 143661 5 5055452373 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_84 : entry false policyL450k17h17 17 17 143661 139550 5 5055426707 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_85 : entry false policyL450k17h17 17 17 139550 136065 5 5055398169 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_86 : entry false policyL450k17h17 17 17 136065 133353 5 5055373403 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_87 : entry false policyL450k17h17 17 17 133353 131133 5 5055353741 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_88 : entry false policyL450k17h17 17 17 131133 129452 5 5055337381 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_89 : entry false policyL450k17h17 17 17 129452 128094 5 5055324825 125000 250000 = true := by
  decide +kernel

private theorem partL450k17h17_91 : entry false policyL450k17h17 17 17 128094 121549 5 5075314593 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_92 : entry false policyL450k17h17 17 17 121549 116577 5 5075263711 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_93 : entry false policyL450k17h17 17 17 116577 112051 5 4875223065 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_94 : entry false policyL450k17h17 17 17 112051 108247 5 5075184909 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_95 : entry false policyL450k17h17 17 17 108247 104752 5 5075151397 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_96 : entry false policyL450k17h17 17 17 104752 102467 5 5075119455 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_97 : entry false policyL450k17h17 17 17 102467 99767 5 104003196840 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_98 : entry false policyL450k17h17 17 17 99767 96220 5 113713180360 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_99 : entry false policyL450k17h17 17 17 96220 91724 5 1030900 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_100 : entry false policyL450k17h17 17 17 91724 85405 5 983070 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_101 : entry false policyL450k17h17 17 17 85405 76324 5 909966 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_102 : entry false policyL450k17h17 17 17 76324 61039 5 787620 125000 187500 = true := by
  decide +kernel

private theorem partL450k17h17_103 : entry false policyL450k17h17 17 17 61039 31171 5 257986710784 125000 187500 = true := by
  decide +kernel

private theorem chainL450k17h17_104 : ChainAt false policyL450k17h17 17 17 31171 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 31171) < 125000)

private theorem chainL450k17h17_103 : ChainAt false policyL450k17h17 17 17 61039 125000 187500 :=
  ChainAt.cons partL450k17h17_103 (chainL450k17h17_104)

private theorem partL450k17h17_105 : entry false policyL450k17h17 17 17 128094 117873 5 5075215817 187500 250000 = true := by
  decide +kernel

private theorem partL450k17h17_106 : entry false policyL450k17h17 17 17 117873 108699 5 5075110743 187500 250000 = true := by
  decide +kernel

private theorem partL450k17h17_107 : entry false policyL450k17h17 17 17 108699 101508 5 5275001563 187500 250000 = true := by
  decide +kernel

private theorem partL450k17h17_108 : entry false policyL450k17h17 17 17 101508 93849 5 894542 187500 250000 = true := by
  decide +kernel

private theorem partL450k17h17_109 : entry false policyL450k17h17 17 17 93849 78977 5 757108 187500 250000 = true := by
  decide +kernel

private theorem chainL450k17h17_110 : ChainAt false policyL450k17h17 17 17 78977 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 78977) < 187500)

private theorem chainL450k17h17_90 : ChainAt false policyL450k17h17 17 17 128094 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL450k17h17_91 (ChainAt.cons partL450k17h17_92 (ChainAt.cons partL450k17h17_93 (ChainAt.cons partL450k17h17_94 (ChainAt.cons partL450k17h17_95 (ChainAt.cons partL450k17h17_96 (ChainAt.cons partL450k17h17_97 (ChainAt.cons partL450k17h17_98 (ChainAt.cons partL450k17h17_99 (ChainAt.cons partL450k17h17_100 (ChainAt.cons partL450k17h17_101 (ChainAt.cons partL450k17h17_102 (chainL450k17h17_103))))))))))))) (ChainAt.cons partL450k17h17_105 (ChainAt.cons partL450k17h17_106 (ChainAt.cons partL450k17h17_107 (ChainAt.cons partL450k17h17_108 (ChainAt.cons partL450k17h17_109 (chainL450k17h17_110))))))

private theorem chainL450k17h17_89 : ChainAt false policyL450k17h17 17 17 129452 125000 250000 :=
  ChainAt.cons partL450k17h17_89 (chainL450k17h17_90)

private theorem chainL450k17h17_75 : ChainAt false policyL450k17h17 17 17 172583 125000 250000 :=
  ChainAt.cons partL450k17h17_75 (ChainAt.cons partL450k17h17_76 (ChainAt.cons partL450k17h17_77 (ChainAt.cons partL450k17h17_78 (ChainAt.cons partL450k17h17_79 (ChainAt.cons partL450k17h17_80 (ChainAt.cons partL450k17h17_81 (ChainAt.cons partL450k17h17_82 (ChainAt.cons partL450k17h17_83 (ChainAt.cons partL450k17h17_84 (ChainAt.cons partL450k17h17_85 (ChainAt.cons partL450k17h17_86 (ChainAt.cons partL450k17h17_87 (ChainAt.cons partL450k17h17_88 (chainL450k17h17_89))))))))))))))

private theorem chainL450k17h17_8 : ChainAt false policyL450k17h17 17 17 211449 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k17h17_9 (ChainAt.cons partL450k17h17_10 (ChainAt.cons partL450k17h17_11 (ChainAt.cons partL450k17h17_12 (chainL450k17h17_13))))) (ChainAt.cons partL450k17h17_71 (ChainAt.cons partL450k17h17_72 (ChainAt.cons partL450k17h17_73 (ChainAt.cons partL450k17h17_74 (chainL450k17h17_75)))))

private theorem partL450k17h17_111 : entry false policyL450k17h17 17 17 245759 222802 4 1982211 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_112 : entry false policyL450k17h17 17 17 222802 206957 4 5655857813 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_113 : entry false policyL450k17h17 17 17 206957 196481 4 5655760181 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_114 : entry false policyL450k17h17 17 17 196481 191465 5 5655691205 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_115 : entry false policyL450k17h17 17 17 191465 188270 4 5453656509 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_116 : entry false policyL450k17h17 17 17 188270 186678 4 5453633985 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_117 : entry false policyL450k17h17 17 17 186678 185310 4 5455622593 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_118 : entry false policyL450k17h17 17 17 185310 183865 4 5455612709 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_119 : entry false policyL450k17h17 17 17 183865 178680 4 5253601969 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_120 : entry false policyL450k17h17 17 17 178680 171863 4 5253563287 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_121 : entry false policyL450k17h17 17 17 171863 161922 4 5255510159 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_122 : entry false policyL450k17h17 17 17 161922 150442 5 5255427181 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_123 : entry false policyL450k17h17 17 17 150442 138051 5 5255320855 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_124 : entry false policyL450k17h17 17 17 138051 124094 5 5255187615 250000 500000 = true := by
  decide +kernel

private theorem partL450k17h17_125 : entry false policyL450k17h17 17 17 124094 107186 5 5274995563 250000 500000 = true := by
  decide +kernel

private theorem chainL450k17h17_126 : ChainAt false policyL450k17h17 17 17 107186 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107186) < 250000)

private theorem chainL450k17h17_121 : ChainAt false policyL450k17h17 17 17 171863 250000 500000 :=
  ChainAt.cons partL450k17h17_121 (ChainAt.cons partL450k17h17_122 (ChainAt.cons partL450k17h17_123 (ChainAt.cons partL450k17h17_124 (ChainAt.cons partL450k17h17_125 (chainL450k17h17_126)))))

private theorem chainL450k17h17_2 : ChainAt false policyL450k17h17 17 17 245759 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k17h17_3 (ChainAt.cons partL450k17h17_4 (ChainAt.cons partL450k17h17_5 (ChainAt.cons partL450k17h17_6 (ChainAt.cons partL450k17h17_7 (chainL450k17h17_8)))))) (ChainAt.cons partL450k17h17_111 (ChainAt.cons partL450k17h17_112 (ChainAt.cons partL450k17h17_113 (ChainAt.cons partL450k17h17_114 (ChainAt.cons partL450k17h17_115 (ChainAt.cons partL450k17h17_116 (ChainAt.cons partL450k17h17_117 (ChainAt.cons partL450k17h17_118 (ChainAt.cons partL450k17h17_119 (ChainAt.cons partL450k17h17_120 (chainL450k17h17_121)))))))))))

private theorem partL450k17h17_127 : entry false policyL450k17h17 17 17 254000 227930 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k17h17_128 : entry false policyL450k17h17 17 17 227930 200067 4 1809291 500000 1000000 = true := by
  decide +kernel

private theorem partL450k17h17_129 : entry false policyL450k17h17 17 17 200067 163879 5 1453413 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k17h17_130 : ChainAt false policyL450k17h17 17 17 163879 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 163879) < 500000)

private theorem chainL450k17h17_0 : ChainAt false policyL450k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL450k17h17_1 (chainL450k17h17_2)) (ChainAt.cons partL450k17h17_127 (ChainAt.cons partL450k17h17_128 (ChainAt.cons partL450k17h17_129 (chainL450k17h17_130))))

private theorem coverL450k17h17 : Covers false policyL450k17h17 17 17 :=
  chainL450k17h17_0

theorem rangeL450k17h17 : Section 450 453 17 17 :=
  section_of (N:=450) (M:=453) (k:=17) (H:=17) (p:=12898) (u:=106456) (P:=38518) coverL450k17h17 tollL450k17h17 gainL450k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
