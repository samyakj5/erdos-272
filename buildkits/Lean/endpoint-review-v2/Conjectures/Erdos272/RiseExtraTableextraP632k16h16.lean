module

public import Conjectures.Erdos272.RiseExtraForceChain

/-! Refined column bounds for boards 632 to 660, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
open Conjectures.Erdos272.ShortBound.RiseForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP632k16h16 : Mid.Policy := ⟨632, 660, 7, 4, 9417, 96898, false⟩

private theorem gainextraP632k16h16 : WorstPoint.Gram.checkGain false 16 33972 632 29 = true := by
  decide +kernel

private theorem tollextraP632k16h16 : WorstPoint.hitToll policyextraP632k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraP632k16h16_0 : entry false policyextraP632k16h16 16 16 254000 153805 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_1 : entry false policyextraP632k16h16 16 16 153805 125851 3 1571921 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_2 : entry false policyextraP632k16h16 16 16 125851 112681 3 1422221 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_3 : entry false policyextraP632k16h16 16 16 112681 97211 4 1345921 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_4 : entry false policyextraP632k16h16 16 16 97211 85617 4 1250349 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_5 : entry false policyextraP632k16h16 16 16 85617 76982 4 1173617 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_6 : entry false policyextraP632k16h16 16 16 76982 70569 4 1113027 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_7 : entry false policyextraP632k16h16 16 16 70569 65792 4 1065795 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_8 : entry false policyextraP632k16h16 16 16 65792 62193 4 1029201 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_9 : entry false policyextraP632k16h16 16 16 62193 59499 4 1000743 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_10 : entry false policyextraP632k16h16 16 16 59499 57533 4 978899 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_11 : entry false policyextraP632k16h16 16 16 57533 56110 4 962643 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_12 : entry false policyextraP632k16h16 16 16 56110 55073 4 950703 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_13 : entry false policyextraP632k16h16 16 16 55073 54310 4 941907 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_14 : entry false policyextraP632k16h16 16 16 54310 53683 4 935383 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_15 : entry false policyextraP632k16h16 16 16 53683 53202 4 929985 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_16 : entry false policyextraP632k16h16 16 16 53202 52852 4 925825 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_17 : entry false policyextraP632k16h16 16 16 52852 52602 4 922785 0 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_19 : entry false policyextraP632k16h16 16 16 52602 49066 4 920607 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_20 : entry false policyextraP632k16h16 16 16 49066 46851 4 889235 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_21 : entry false policyextraP632k16h16 16 16 46851 45533 4 869005 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_22 : entry false policyextraP632k16h16 16 16 45533 44738 4 856741 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_23 : entry false policyextraP632k16h16 16 16 44738 44115 4 849257 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_24 : entry false policyextraP632k16h16 16 16 44115 43752 4 843345 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_25 : entry false policyextraP632k16h16 16 16 43752 43529 4 839881 0 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_27 : entry false policyextraP632k16h16 16 16 43529 41649 4 837747 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_28 : entry false policyextraP632k16h16 16 16 41649 40461 4 819525 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_29 : entry false policyextraP632k16h16 16 16 40461 39732 4 807799 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_30 : entry false policyextraP632k16h16 16 16 39732 39213 4 800517 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_31 : entry false policyextraP632k16h16 16 16 39213 38853 4 795293 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_32 : entry false policyextraP632k16h16 16 16 38853 38629 4 791649 0 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_34 : entry false policyextraP632k16h16 16 16 38629 37602 4 789373 0 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_35 : entry false policyextraP632k16h16 16 16 37602 36938 4 778851 0 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_36 : entry false policyextraP632k16h16 16 16 36938 36498 4 771973 0 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_37 : entry false policyextraP632k16h16 16 16 36498 36220 4 767379 0 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_39 : entry false policyextraP632k16h16 16 16 36220 35609 4 764465 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_40 : entry false policyextraP632k16h16 16 16 35609 35234 4 758015 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_41 : entry false policyextraP632k16h16 16 16 35234 34990 4 754031 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_42 : entry false policyextraP632k16h16 16 16 34990 34684 4 751426 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_43 : entry false policyextraP632k16h16 16 16 34684 34016 4 748146 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_44 : entry false policyextraP632k16h16 16 16 34016 32520 4 740938 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_45 : entry false policyextraP632k16h16 16 16 32520 29189 4 724534 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_46 : entry false policyextraP632k16h16 16 16 29189 21703 4 686592 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_47 : entry false policyextraP632k16h16 16 16 21703 4248 4 592478 0 6963 = true := by
  decide +kernel

private theorem partextraP632k16h16_48 : entry false policyextraP632k16h16 16 16 4248 0 2 263908 0 6963 = true := by
  decide +kernel

private theorem chainextraP632k16h16_41 : ChainAt false policyextraP632k16h16 16 16 35234 0 6963 :=
  ChainAt.cons partextraP632k16h16_41 (ChainAt.cons partextraP632k16h16_42 (ChainAt.cons partextraP632k16h16_43 (ChainAt.cons partextraP632k16h16_44 (ChainAt.cons partextraP632k16h16_45 (ChainAt.cons partextraP632k16h16_46 (ChainAt.cons partextraP632k16h16_47 (ChainAt.endAt partextraP632k16h16_48)))))))

private theorem partextraP632k16h16_49 : entry false policyextraP632k16h16 16 16 36220 35507 4 741013 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_50 : entry false policyextraP632k16h16 16 16 35507 35078 4 733091 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_51 : entry false policyextraP632k16h16 16 16 35078 34232 4 728280 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_52 : entry false policyextraP632k16h16 16 16 34232 32352 4 718698 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_53 : entry false policyextraP632k16h16 16 16 32352 28136 4 696922 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_54 : entry false policyextraP632k16h16 16 16 28136 18570 4 645352 6963 13926 = true := by
  decide +kernel

private theorem partextraP632k16h16_55 : entry false policyextraP632k16h16 16 16 18570 0 3 508666 6963 13926 = true := by
  decide +kernel

private theorem chainextraP632k16h16_51 : ChainAt false policyextraP632k16h16 16 16 35078 6963 13926 :=
  ChainAt.cons partextraP632k16h16_51 (ChainAt.cons partextraP632k16h16_52 (ChainAt.cons partextraP632k16h16_53 (ChainAt.cons partextraP632k16h16_54 (ChainAt.endAt partextraP632k16h16_55))))

private theorem chainextraP632k16h16_38 : ChainAt false policyextraP632k16h16 16 16 36220 0 13926 :=
  ChainAt.split (mid:=6963) (ChainAt.cons partextraP632k16h16_39 (ChainAt.cons partextraP632k16h16_40 (chainextraP632k16h16_41))) (ChainAt.cons partextraP632k16h16_49 (ChainAt.cons partextraP632k16h16_50 (chainextraP632k16h16_51)))

private theorem partextraP632k16h16_56 : entry false policyextraP632k16h16 16 16 38629 37492 4 743397 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_57 : entry false policyextraP632k16h16 16 16 37492 36716 4 730511 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_58 : entry false policyextraP632k16h16 16 16 36716 36183 4 721579 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_59 : entry false policyextraP632k16h16 16 16 36183 35832 4 715375 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_60 : entry false policyextraP632k16h16 16 16 35832 35603 4 711259 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_61 : entry false policyextraP632k16h16 16 16 35603 35092 4 708560 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_62 : entry false policyextraP632k16h16 16 16 35092 33972 4 702500 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_63 : entry false policyextraP632k16h16 16 16 33972 31474 4 689020 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_64 : entry false policyextraP632k16h16 16 16 31474 25824 4 657912 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_65 : entry false policyextraP632k16h16 16 16 25824 12729 4 581100 13926 27852 = true := by
  decide +kernel

private theorem partextraP632k16h16_66 : entry false policyextraP632k16h16 16 16 12729 0 2 336064 13926 27852 = true := by
  decide +kernel

private theorem chainextraP632k16h16_63 : ChainAt false policyextraP632k16h16 16 16 33972 13926 27852 :=
  ChainAt.cons partextraP632k16h16_63 (ChainAt.cons partextraP632k16h16_64 (ChainAt.cons partextraP632k16h16_65 (ChainAt.endAt partextraP632k16h16_66)))

private theorem chainextraP632k16h16_33 : ChainAt false policyextraP632k16h16 16 16 38629 0 27852 :=
  ChainAt.split (mid:=13926) (ChainAt.cons partextraP632k16h16_34 (ChainAt.cons partextraP632k16h16_35 (ChainAt.cons partextraP632k16h16_36 (ChainAt.cons partextraP632k16h16_37 (chainextraP632k16h16_38))))) (ChainAt.cons partextraP632k16h16_56 (ChainAt.cons partextraP632k16h16_57 (ChainAt.cons partextraP632k16h16_58 (ChainAt.cons partextraP632k16h16_59 (ChainAt.cons partextraP632k16h16_60 (ChainAt.cons partextraP632k16h16_61 (ChainAt.cons partextraP632k16h16_62 (chainextraP632k16h16_63))))))))

private theorem chainextraP632k16h16_27 : ChainAt false policyextraP632k16h16 16 16 43529 0 27852 :=
  ChainAt.cons partextraP632k16h16_27 (ChainAt.cons partextraP632k16h16_28 (ChainAt.cons partextraP632k16h16_29 (ChainAt.cons partextraP632k16h16_30 (ChainAt.cons partextraP632k16h16_31 (ChainAt.cons partextraP632k16h16_32 (chainextraP632k16h16_33))))))

private theorem partextraP632k16h16_67 : entry false policyextraP632k16h16 16 16 43529 41349 4 749377 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_68 : entry false policyextraP632k16h16 16 16 41349 39910 4 723639 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_69 : entry false policyextraP632k16h16 16 16 39910 38827 4 706089 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_70 : entry false policyextraP632k16h16 16 16 38827 38076 4 692561 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_71 : entry false policyextraP632k16h16 16 16 38076 37587 4 683007 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_72 : entry false policyextraP632k16h16 16 16 37587 37230 4 676707 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_73 : entry false policyextraP632k16h16 16 16 37230 36983 4 672067 27852 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_75 : entry false policyextraP632k16h16 16 16 36983 35872 4 668837 27852 41778 = true := by
  decide +kernel

private theorem partextraP632k16h16_76 : entry false policyextraP632k16h16 16 16 35872 34105 4 654084 27852 41778 = true := by
  decide +kernel

private theorem partextraP632k16h16_77 : entry false policyextraP632k16h16 16 16 34105 30105 4 629840 27852 41778 = true := by
  decide +kernel

private theorem partextraP632k16h16_78 : entry false policyextraP632k16h16 16 16 30105 20870 4 570732 27852 41778 = true := by
  decide +kernel

private theorem partextraP632k16h16_79 : entry false policyextraP632k16h16 16 16 20870 0 3 396850 27852 41778 = true := by
  decide +kernel

private theorem partextraP632k16h16_80 : entry false policyextraP632k16h16 16 16 36983 34115 5 601039 41778 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_81 : entry false policyextraP632k16h16 16 16 34115 28059 4 554302 41778 55705 = true := by
  decide +kernel

private theorem partextraP632k16h16_82 : entry false policyextraP632k16h16 16 16 28059 13400 4 435614 41778 55705 = true := by
  decide +kernel

private theorem chainextraP632k16h16_83 : ChainAt false policyextraP632k16h16 16 16 13400 41778 55705 :=
  ChainAt.close (by decide +kernel : min 55705 (Maple.exteriorCost 13400) < 41778)

private theorem chainextraP632k16h16_74 : ChainAt false policyextraP632k16h16 16 16 36983 27852 55705 :=
  ChainAt.split (mid:=41778) (ChainAt.cons partextraP632k16h16_75 (ChainAt.cons partextraP632k16h16_76 (ChainAt.cons partextraP632k16h16_77 (ChainAt.cons partextraP632k16h16_78 (ChainAt.endAt partextraP632k16h16_79))))) (ChainAt.cons partextraP632k16h16_80 (ChainAt.cons partextraP632k16h16_81 (ChainAt.cons partextraP632k16h16_82 (chainextraP632k16h16_83))))

private theorem chainextraP632k16h16_67 : ChainAt false policyextraP632k16h16 16 16 43529 27852 55705 :=
  ChainAt.cons partextraP632k16h16_67 (ChainAt.cons partextraP632k16h16_68 (ChainAt.cons partextraP632k16h16_69 (ChainAt.cons partextraP632k16h16_70 (ChainAt.cons partextraP632k16h16_71 (ChainAt.cons partextraP632k16h16_72 (ChainAt.cons partextraP632k16h16_73 (chainextraP632k16h16_74)))))))

private theorem chainextraP632k16h16_26 : ChainAt false policyextraP632k16h16 16 16 43529 0 55705 :=
  ChainAt.split (mid:=27852) (chainextraP632k16h16_27) (chainextraP632k16h16_67)

private theorem partextraP632k16h16_84 : entry false policyextraP632k16h16 16 16 52602 48374 4 753677 55705 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_85 : entry false policyextraP632k16h16 16 16 48374 44685 4 698355 55705 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_86 : entry false policyextraP632k16h16 16 16 44685 41353 4 645397 55705 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_87 : entry false policyextraP632k16h16 16 16 41353 38042 5 592545 55705 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_88 : entry false policyextraP632k16h16 16 16 38042 33292 5 533473 55705 1000000 = true := by
  decide +kernel

private theorem partextraP632k16h16_89 : entry false policyextraP632k16h16 16 16 33292 23070 4 429958 55705 1000000 = true := by
  decide +kernel

private theorem chainextraP632k16h16_90 : ChainAt false policyextraP632k16h16 16 16 23070 55705 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23070) < 55705)

private theorem chainextraP632k16h16_18 : ChainAt false policyextraP632k16h16 16 16 52602 0 1000000 :=
  ChainAt.split (mid:=55705) (ChainAt.cons partextraP632k16h16_19 (ChainAt.cons partextraP632k16h16_20 (ChainAt.cons partextraP632k16h16_21 (ChainAt.cons partextraP632k16h16_22 (ChainAt.cons partextraP632k16h16_23 (ChainAt.cons partextraP632k16h16_24 (ChainAt.cons partextraP632k16h16_25 (chainextraP632k16h16_26)))))))) (ChainAt.cons partextraP632k16h16_84 (ChainAt.cons partextraP632k16h16_85 (ChainAt.cons partextraP632k16h16_86 (ChainAt.cons partextraP632k16h16_87 (ChainAt.cons partextraP632k16h16_88 (ChainAt.cons partextraP632k16h16_89 (chainextraP632k16h16_90)))))))

private theorem chainextraP632k16h16_13 : ChainAt false policyextraP632k16h16 16 16 55073 0 1000000 :=
  ChainAt.cons partextraP632k16h16_13 (ChainAt.cons partextraP632k16h16_14 (ChainAt.cons partextraP632k16h16_15 (ChainAt.cons partextraP632k16h16_16 (ChainAt.cons partextraP632k16h16_17 (chainextraP632k16h16_18)))))

private theorem coverextraP632k16h16 : Covers false policyextraP632k16h16 16 16 :=
  ChainAt.cons partextraP632k16h16_0 (ChainAt.cons partextraP632k16h16_1 (ChainAt.cons partextraP632k16h16_2 (ChainAt.cons partextraP632k16h16_3 (ChainAt.cons partextraP632k16h16_4 (ChainAt.cons partextraP632k16h16_5 (ChainAt.cons partextraP632k16h16_6 (ChainAt.cons partextraP632k16h16_7 (ChainAt.cons partextraP632k16h16_8 (ChainAt.cons partextraP632k16h16_9 (ChainAt.cons partextraP632k16h16_10 (ChainAt.cons partextraP632k16h16_11 (ChainAt.cons partextraP632k16h16_12 (chainextraP632k16h16_13)))))))))))))

theorem rangeextraP632k16h16 : Section false 632 660 16 16 :=
  section_of (p:=9417) (u:=96898) (P:=33972) coverextraP632k16h16 tollextraP632k16h16 gainextraP632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraForceCheck
