module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL590k15h15 : Mid.Policy := ⟨590, 603, 8, 5, 9355, 99403, false⟩

private theorem gainL590k15h15 : WorstPoint.Gram.checkGain true 14 33780 590 14 = true := by
  decide +kernel

private theorem tollL590k15h15 : WorstPoint.crestToll policyL590k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL590k15h15_0 : entry false policyL590k15h15 15 15 254000 150095 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_1 : entry false policyL590k15h15 15 15 150095 125542 3 1553195 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_2 : entry false policyL590k15h15 15 15 125542 113006 3 1420789 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_3 : entry false policyL590k15h15 15 15 113006 99251 3 1348167 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_4 : entry false policyL590k15h15 15 15 99251 89785 4 1263677 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_5 : entry false policyL590k15h15 15 15 89785 82665 4 1202077 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_6 : entry false policyL590k15h15 15 15 82665 76728 4 1153573 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_7 : entry false policyL590k15h15 15 15 76728 72129 4 1111505 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_8 : entry false policyL590k15h15 15 15 72129 68380 4 1077785 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_9 : entry false policyL590k15h15 15 15 68380 65264 4 1049495 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_10 : entry false policyL590k15h15 15 15 65264 62831 4 1025385 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_11 : entry false policyL590k15h15 15 15 62831 60960 4 1006157 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_12 : entry false policyL590k15h15 15 15 60960 59498 4 991115 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_13 : entry false policyL590k15h15 15 15 59498 58290 4 979201 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_14 : entry false policyL590k15h15 15 15 58290 57322 4 969245 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_15 : entry false policyL590k15h15 15 15 57322 56602 4 961193 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_16 : entry false policyL590k15h15 15 15 56602 56053 4 955159 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_17 : entry false policyL590k15h15 15 15 56053 55471 4 950533 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_18 : entry false policyL590k15h15 15 15 55471 55048 4 945603 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_19 : entry false policyL590k15h15 15 15 55048 54729 4 942005 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_20 : entry false policyL590k15h15 15 15 54729 54460 4 939281 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_21 : entry false policyL590k15h15 15 15 54460 54240 4 936979 0 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_23 : entry false policyL590k15h15 15 15 54240 50398 4 935091 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_24 : entry false policyL590k15h15 15 15 50398 47847 4 901491 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_25 : entry false policyL590k15h15 15 15 47847 46153 4 878471 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_26 : entry false policyL590k15h15 15 15 46153 44942 4 862841 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_27 : entry false policyL590k15h15 15 15 44942 44173 4 851493 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_28 : entry false policyL590k15h15 15 15 44173 43604 4 844207 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_29 : entry false policyL590k15h15 15 15 43604 43197 4 838775 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_30 : entry false policyL590k15h15 15 15 43197 42925 4 834867 0 57553 = true := by
  decide +kernel

private theorem partL590k15h15_32 : entry false policyL590k15h15 15 15 42925 40835 4 832245 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_33 : entry false policyL590k15h15 15 15 40835 39380 4 811819 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_34 : entry false policyL590k15h15 15 15 39380 38364 4 797287 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_35 : entry false policyL590k15h15 15 15 38364 37714 4 786981 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_36 : entry false policyL590k15h15 15 15 37714 37175 4 780315 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_37 : entry false policyL590k15h15 15 15 37175 36788 4 774745 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_38 : entry false policyL590k15h15 15 15 36788 36530 4 770719 0 28776 = true := by
  decide +kernel

private theorem partL590k15h15_40 : entry false policyL590k15h15 15 15 36530 35456 4 768025 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_41 : entry false policyL590k15h15 15 15 35456 34544 4 950919707620 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_42 : entry false policyL590k15h15 15 15 34544 32730 4 955177702128 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_43 : entry false policyL590k15h15 15 15 32730 29106 4 963677690844 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_44 : entry false policyL590k15h15 15 15 29106 21733 4 980787666716 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_45 : entry false policyL590k15h15 15 15 21733 6303 4 1016145609340 0 14388 = true := by
  decide +kernel

private theorem partL590k15h15_46 : entry false policyL590k15h15 15 15 6303 0 2 321076 0 14388 = true := by
  decide +kernel

private theorem chainL590k15h15_41 : ChainAt false policyL590k15h15 15 15 35456 0 14388 :=
  ChainAt.cons partL590k15h15_41 (ChainAt.cons partL590k15h15_42 (ChainAt.cons partL590k15h15_43 (ChainAt.cons partL590k15h15_44 (ChainAt.cons partL590k15h15_45 (ChainAt.endAt partL590k15h15_46)))))

private theorem partL590k15h15_47 : entry false policyL590k15h15 15 15 36530 35183 4 718003 14388 28776 = true := by
  decide +kernel

private theorem partL590k15h15_48 : entry false policyL590k15h15 15 15 35183 33324 4 895411597512 14388 28776 = true := by
  decide +kernel

private theorem partL590k15h15_49 : entry false policyL590k15h15 15 15 33324 29542 4 904015583532 14388 28776 = true := by
  decide +kernel

private theorem partL590k15h15_50 : entry false policyL590k15h15 15 15 29542 21746 4 921651552598 14388 28776 = true := by
  decide +kernel

private theorem partL590k15h15_51 : entry false policyL590k15h15 15 15 21746 5196 4 958595474264 14388 28776 = true := by
  decide +kernel

private theorem chainL590k15h15_52 : ChainAt false policyL590k15h15 15 15 5196 14388 28776 :=
  ChainAt.close (by decide +kernel : min 28776 (Maple.exteriorCost 5196) < 14388)

private theorem chainL590k15h15_48 : ChainAt false policyL590k15h15 15 15 35183 14388 28776 :=
  ChainAt.cons partL590k15h15_48 (ChainAt.cons partL590k15h15_49 (ChainAt.cons partL590k15h15_50 (ChainAt.cons partL590k15h15_51 (chainL590k15h15_52))))

private theorem chainL590k15h15_39 : ChainAt false policyL590k15h15 15 15 36530 0 28776 :=
  ChainAt.split (mid:=14388) (ChainAt.cons partL590k15h15_40 (chainL590k15h15_41)) (ChainAt.cons partL590k15h15_47 (chainL590k15h15_48))

private theorem partL590k15h15_53 : entry false policyL590k15h15 15 15 42925 40509 4 739227 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_54 : entry false policyL590k15h15 15 15 40509 38678 4 710101 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_55 : entry false policyL590k15h15 15 15 38678 37316 4 687125 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_56 : entry false policyL590k15h15 15 15 37316 36178 4 669471 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_57 : entry false policyL590k15h15 15 15 36178 35322 4 654319 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_58 : entry false policyL590k15h15 15 15 35322 34625 4 642661 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_59 : entry false policyL590k15h15 15 15 34625 34117 4 632995 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_60 : entry false policyL590k15h15 15 15 34117 33748 4 625843 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_61 : entry false policyL590k15h15 15 15 33748 33438 4 620593 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_62 : entry false policyL590k15h15 15 15 33438 33043 4 847075463216 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_63 : entry false policyL590k15h15 15 15 33043 32070 4 610420 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_64 : entry false policyL590k15h15 15 15 32070 29731 4 596062 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_65 : entry false policyL590k15h15 15 15 29731 23844 4 559862 28776 57553 = true := by
  decide +kernel

private theorem partL590k15h15_66 : entry false policyL590k15h15 15 15 23844 8107 4 454266 28776 57553 = true := by
  decide +kernel

private theorem chainL590k15h15_67 : ChainAt false policyL590k15h15 15 15 8107 28776 57553 :=
  ChainAt.close (by decide +kernel : min 57553 (Maple.exteriorCost 8107) < 28776)

private theorem chainL590k15h15_62 : ChainAt false policyL590k15h15 15 15 33438 28776 57553 :=
  ChainAt.cons partL590k15h15_62 (ChainAt.cons partL590k15h15_63 (ChainAt.cons partL590k15h15_64 (ChainAt.cons partL590k15h15_65 (ChainAt.cons partL590k15h15_66 (chainL590k15h15_67)))))

private theorem chainL590k15h15_31 : ChainAt false policyL590k15h15 15 15 42925 0 57553 :=
  ChainAt.split (mid:=28776) (ChainAt.cons partL590k15h15_32 (ChainAt.cons partL590k15h15_33 (ChainAt.cons partL590k15h15_34 (ChainAt.cons partL590k15h15_35 (ChainAt.cons partL590k15h15_36 (ChainAt.cons partL590k15h15_37 (ChainAt.cons partL590k15h15_38 (chainL590k15h15_39)))))))) (ChainAt.cons partL590k15h15_53 (ChainAt.cons partL590k15h15_54 (ChainAt.cons partL590k15h15_55 (ChainAt.cons partL590k15h15_56 (ChainAt.cons partL590k15h15_57 (ChainAt.cons partL590k15h15_58 (ChainAt.cons partL590k15h15_59 (ChainAt.cons partL590k15h15_60 (ChainAt.cons partL590k15h15_61 (chainL590k15h15_62))))))))))

private theorem chainL590k15h15_27 : ChainAt false policyL590k15h15 15 15 44942 0 57553 :=
  ChainAt.cons partL590k15h15_27 (ChainAt.cons partL590k15h15_28 (ChainAt.cons partL590k15h15_29 (ChainAt.cons partL590k15h15_30 (chainL590k15h15_31))))

private theorem partL590k15h15_68 : entry false policyL590k15h15 15 15 54240 49541 4 767205 57553 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_69 : entry false policyL590k15h15 15 15 49541 45231 4 706395 57553 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_70 : entry false policyL590k15h15 15 15 45231 41124 4 644471 57553 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_71 : entry false policyL590k15h15 15 15 41124 36927 4 577757 57553 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_72 : entry false policyL590k15h15 15 15 36927 32253 4 497639 57553 1000000 = true := by
  decide +kernel

private theorem partL590k15h15_73 : entry false policyL590k15h15 15 15 32253 20520 4 740915121968 57553 1000000 = true := by
  decide +kernel

private theorem chainL590k15h15_74 : ChainAt false policyL590k15h15 15 15 20520 57553 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20520) < 57553)

private theorem chainL590k15h15_72 : ChainAt false policyL590k15h15 15 15 36927 57553 1000000 :=
  ChainAt.cons partL590k15h15_72 (ChainAt.cons partL590k15h15_73 (chainL590k15h15_74))

private theorem chainL590k15h15_22 : ChainAt false policyL590k15h15 15 15 54240 0 1000000 :=
  ChainAt.split (mid:=57553) (ChainAt.cons partL590k15h15_23 (ChainAt.cons partL590k15h15_24 (ChainAt.cons partL590k15h15_25 (ChainAt.cons partL590k15h15_26 (chainL590k15h15_27))))) (ChainAt.cons partL590k15h15_68 (ChainAt.cons partL590k15h15_69 (ChainAt.cons partL590k15h15_70 (ChainAt.cons partL590k15h15_71 (chainL590k15h15_72)))))

private theorem chainL590k15h15_13 : ChainAt false policyL590k15h15 15 15 59498 0 1000000 :=
  ChainAt.cons partL590k15h15_13 (ChainAt.cons partL590k15h15_14 (ChainAt.cons partL590k15h15_15 (ChainAt.cons partL590k15h15_16 (ChainAt.cons partL590k15h15_17 (ChainAt.cons partL590k15h15_18 (ChainAt.cons partL590k15h15_19 (ChainAt.cons partL590k15h15_20 (ChainAt.cons partL590k15h15_21 (chainL590k15h15_22)))))))))

private theorem coverL590k15h15 : Covers false policyL590k15h15 15 15 :=
  ChainAt.cons partL590k15h15_0 (ChainAt.cons partL590k15h15_1 (ChainAt.cons partL590k15h15_2 (ChainAt.cons partL590k15h15_3 (ChainAt.cons partL590k15h15_4 (ChainAt.cons partL590k15h15_5 (ChainAt.cons partL590k15h15_6 (ChainAt.cons partL590k15h15_7 (ChainAt.cons partL590k15h15_8 (ChainAt.cons partL590k15h15_9 (ChainAt.cons partL590k15h15_10 (ChainAt.cons partL590k15h15_11 (ChainAt.cons partL590k15h15_12 (chainL590k15h15_13)))))))))))))

theorem rangeL590k15h15 : Section 590 603 15 15 :=
  section_of (p:=9355) (u:=99403) (P:=33780) coverL590k15h15 tollL590k15h15 gainL590k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
