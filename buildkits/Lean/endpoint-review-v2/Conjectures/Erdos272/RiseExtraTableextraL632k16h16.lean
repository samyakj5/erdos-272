module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 632 to 639, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL632k16h16 : Mid.Policy := ⟨632, 639, 7, 4, 9307, 100144, false⟩

private theorem gainextraL632k16h16 : WorstPoint.Gram.checkGain true 15 37603 632 8 = true := by
  decide +kernel

private theorem tollextraL632k16h16 : WorstPoint.hitToll policyextraL632k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL632k16h16_0 : entry false policyextraL632k16h16 16 16 254000 146619 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_1 : entry false policyextraL632k16h16 16 16 146619 124621 3 1534837 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_2 : entry false policyextraL632k16h16 16 16 124621 107897 4 1415269 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_3 : entry false policyextraL632k16h16 16 16 107897 93939 4 1317109 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_4 : entry false policyextraL632k16h16 16 16 93939 83721 4 1229181 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_5 : entry false policyextraL632k16h16 16 16 83721 76224 4 1160585 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_6 : entry false policyextraL632k16h16 16 16 76224 70841 4 1107549 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_7 : entry false policyextraL632k16h16 16 16 70841 67119 4 1067841 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_8 : entry false policyextraL632k16h16 16 16 67119 64279 4 1039495 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_9 : entry false policyextraL632k16h16 16 16 64279 62231 4 1017335 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_10 : entry false policyextraL632k16h16 16 16 62231 60781 4 1001047 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_11 : entry false policyextraL632k16h16 16 16 60781 59790 4 989355 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_12 : entry false policyextraL632k16h16 16 16 59790 59108 4 981281 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_13 : entry false policyextraL632k16h16 16 16 59108 58552 4 975687 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_14 : entry false policyextraL632k16h16 16 16 58552 58135 4 971103 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_15 : entry false policyextraL632k16h16 16 16 58135 57851 4 967651 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_16 : entry false policyextraL632k16h16 16 16 57851 57623 4 965291 0 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_18 : entry false policyextraL632k16h16 16 16 57623 53906 4 963393 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_19 : entry false policyextraL632k16h16 16 16 53906 51734 4 931909 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_20 : entry false policyextraL632k16h16 16 16 51734 50349 4 913007 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_21 : entry false policyextraL632k16h16 16 16 50349 49565 4 900745 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_22 : entry false policyextraL632k16h16 16 16 49565 49123 4 893729 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_23 : entry false policyextraL632k16h16 16 16 49123 48885 4 889751 0 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_25 : entry false policyextraL632k16h16 16 16 48885 46866 4 887601 0 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_26 : entry false policyextraL632k16h16 16 16 46866 45625 4 869145 0 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_27 : entry false policyextraL632k16h16 16 16 45625 44817 4 857603 0 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_28 : entry false policyextraL632k16h16 16 16 44817 44315 4 850003 0 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_29 : entry false policyextraL632k16h16 16 16 44315 44024 4 845247 0 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_31 : entry false policyextraL632k16h16 16 16 44024 42824 4 842477 0 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_32 : entry false policyextraL632k16h16 16 16 42824 42089 4 830961 0 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_33 : entry false policyextraL632k16h16 16 16 42089 41613 4 823827 0 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_34 : entry false policyextraL632k16h16 16 16 41613 41330 4 819173 0 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_35 : entry false policyextraL632k16h16 16 16 41330 41098 4 816393 0 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_37 : entry false policyextraL632k16h16 16 16 41098 40496 4 814107 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_38 : entry false policyextraL632k16h16 16 16 40496 40173 4 808147 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_39 : entry false policyextraL632k16h16 16 16 40173 39575 4 804930 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_40 : entry false policyextraL632k16h16 16 16 39575 38312 4 798940 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_41 : entry false policyextraL632k16h16 16 16 38312 35613 4 786140 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_42 : entry false policyextraL632k16h16 16 16 35613 29865 4 758058 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_43 : entry false policyextraL632k16h16 16 16 29865 17244 4 694460 0 7674 = true := by
  decide +kernel

private theorem partextraL632k16h16_44 : entry false policyextraL632k16h16 16 16 17244 0 3 528466 0 7674 = true := by
  decide +kernel

private theorem chainextraL632k16h16_41 : ChainAt false policyextraL632k16h16 16 16 38312 0 7674 :=
  ChainAt.cons partextraL632k16h16_41 (ChainAt.cons partextraL632k16h16_42 (ChainAt.cons partextraL632k16h16_43 (ChainAt.endAt partextraL632k16h16_44)))

private theorem partextraL632k16h16_45 : entry false policyextraL632k16h16 16 16 41098 40448 4 790827 7674 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_46 : entry false policyextraL632k16h16 16 16 40448 39386 4 784062 7674 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_47 : entry false policyextraL632k16h16 16 16 39386 37148 4 772882 7674 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_48 : entry false policyextraL632k16h16 16 16 37148 32329 4 748762 7674 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_49 : entry false policyextraL632k16h16 16 16 32329 21838 4 693906 7674 15348 = true := by
  decide +kernel

private theorem partextraL632k16h16_50 : entry false policyextraL632k16h16 16 16 21838 0 3 555440 7674 15348 = true := by
  decide +kernel

private theorem chainextraL632k16h16_49 : ChainAt false policyextraL632k16h16 16 16 32329 7674 15348 :=
  ChainAt.cons partextraL632k16h16_49 (ChainAt.endAt partextraL632k16h16_50)

private theorem chainextraL632k16h16_36 : ChainAt false policyextraL632k16h16 16 16 41098 0 15348 :=
  ChainAt.split (mid:=7674) (ChainAt.cons partextraL632k16h16_37 (ChainAt.cons partextraL632k16h16_38 (ChainAt.cons partextraL632k16h16_39 (ChainAt.cons partextraL632k16h16_40 (chainextraL632k16h16_41))))) (ChainAt.cons partextraL632k16h16_45 (ChainAt.cons partextraL632k16h16_46 (ChainAt.cons partextraL632k16h16_47 (ChainAt.cons partextraL632k16h16_48 (chainextraL632k16h16_49)))))

private theorem partextraL632k16h16_51 : entry false policyextraL632k16h16 16 16 44024 42788 4 797143 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_52 : entry false policyextraL632k16h16 16 16 42788 42001 4 784075 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_53 : entry false policyextraL632k16h16 16 16 42001 41517 4 775635 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_54 : entry false policyextraL632k16h16 16 16 41517 41147 4 770397 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_55 : entry false policyextraL632k16h16 16 16 41147 40510 4 766366 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_56 : entry false policyextraL632k16h16 16 16 40510 39176 4 759374 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_57 : entry false policyextraL632k16h16 16 16 39176 36332 4 744512 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_58 : entry false policyextraL632k16h16 16 16 36332 30142 4 711740 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_59 : entry false policyextraL632k16h16 16 16 30142 16437 4 634256 15348 30696 = true := by
  decide +kernel

private theorem partextraL632k16h16_60 : entry false policyextraL632k16h16 16 16 16437 0 2 409596 15348 30696 = true := by
  decide +kernel

private theorem chainextraL632k16h16_30 : ChainAt false policyextraL632k16h16 16 16 44024 0 30696 :=
  ChainAt.split (mid:=15348) (ChainAt.cons partextraL632k16h16_31 (ChainAt.cons partextraL632k16h16_32 (ChainAt.cons partextraL632k16h16_33 (ChainAt.cons partextraL632k16h16_34 (ChainAt.cons partextraL632k16h16_35 (chainextraL632k16h16_36)))))) (ChainAt.cons partextraL632k16h16_51 (ChainAt.cons partextraL632k16h16_52 (ChainAt.cons partextraL632k16h16_53 (ChainAt.cons partextraL632k16h16_54 (ChainAt.cons partextraL632k16h16_55 (ChainAt.cons partextraL632k16h16_56 (ChainAt.cons partextraL632k16h16_57 (ChainAt.cons partextraL632k16h16_58 (ChainAt.cons partextraL632k16h16_59 (ChainAt.endAt partextraL632k16h16_60))))))))))

private theorem chainextraL632k16h16_27 : ChainAt false policyextraL632k16h16 16 16 45625 0 30696 :=
  ChainAt.cons partextraL632k16h16_27 (ChainAt.cons partextraL632k16h16_28 (ChainAt.cons partextraL632k16h16_29 (chainextraL632k16h16_30)))

private theorem partextraL632k16h16_61 : entry false policyextraL632k16h16 16 16 48885 46740 4 799687 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_62 : entry false policyextraL632k16h16 16 16 46740 45245 4 775959 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_63 : entry false policyextraL632k16h16 16 16 45245 44276 4 758943 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_64 : entry false policyextraL632k16h16 16 16 44276 43674 4 747687 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_65 : entry false policyextraL632k16h16 16 16 43674 43290 4 740601 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_66 : entry false policyextraL632k16h16 16 16 43290 43037 4 736041 30696 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_68 : entry false policyextraL632k16h16 16 16 43037 41818 4 733019 30696 46044 = true := by
  decide +kernel

private theorem partextraL632k16h16_69 : entry false policyextraL632k16h16 16 16 41818 40174 4 718266 30696 46044 = true := by
  decide +kernel

private theorem partextraL632k16h16_70 : entry false policyextraL632k16h16 16 16 40174 36587 4 697826 30696 46044 = true := by
  decide +kernel

private theorem partextraL632k16h16_71 : entry false policyextraL632k16h16 16 16 36587 28711 4 650762 30696 46044 = true := by
  decide +kernel

private theorem partextraL632k16h16_72 : entry false policyextraL632k16h16 16 16 28711 10730 4 531044 30696 46044 = true := by
  decide +kernel

private theorem chainextraL632k16h16_73 : ChainAt false policyextraL632k16h16 16 16 10730 30696 46044 :=
  ChainAt.close (by decide +kernel : min 46044 (Maple.exteriorCost 10730) < 30696)

private theorem partextraL632k16h16_74 : entry false policyextraL632k16h16 16 16 43037 40379 5 668631 46044 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_75 : entry false policyextraL632k16h16 16 16 40379 34828 4 630258 46044 61392 = true := by
  decide +kernel

private theorem partextraL632k16h16_76 : entry false policyextraL632k16h16 16 16 34828 22220 4 539560 46044 61392 = true := by
  decide +kernel

private theorem chainextraL632k16h16_77 : ChainAt false policyextraL632k16h16 16 16 22220 46044 61392 :=
  ChainAt.close (by decide +kernel : min 61392 (Maple.exteriorCost 22220) < 46044)

private theorem chainextraL632k16h16_67 : ChainAt false policyextraL632k16h16 16 16 43037 30696 61392 :=
  ChainAt.split (mid:=46044) (ChainAt.cons partextraL632k16h16_68 (ChainAt.cons partextraL632k16h16_69 (ChainAt.cons partextraL632k16h16_70 (ChainAt.cons partextraL632k16h16_71 (ChainAt.cons partextraL632k16h16_72 (chainextraL632k16h16_73)))))) (ChainAt.cons partextraL632k16h16_74 (ChainAt.cons partextraL632k16h16_75 (ChainAt.cons partextraL632k16h16_76 (chainextraL632k16h16_77))))

private theorem chainextraL632k16h16_63 : ChainAt false policyextraL632k16h16 16 16 45245 30696 61392 :=
  ChainAt.cons partextraL632k16h16_63 (ChainAt.cons partextraL632k16h16_64 (ChainAt.cons partextraL632k16h16_65 (ChainAt.cons partextraL632k16h16_66 (chainextraL632k16h16_67))))

private theorem chainextraL632k16h16_24 : ChainAt false policyextraL632k16h16 16 16 48885 0 61392 :=
  ChainAt.split (mid:=30696) (ChainAt.cons partextraL632k16h16_25 (ChainAt.cons partextraL632k16h16_26 (chainextraL632k16h16_27))) (ChainAt.cons partextraL632k16h16_61 (ChainAt.cons partextraL632k16h16_62 (chainextraL632k16h16_63)))

private theorem partextraL632k16h16_78 : entry false policyextraL632k16h16 16 16 57623 53411 4 793749 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_79 : entry false policyextraL632k16h16 16 16 53411 49938 4 741223 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_80 : entry false policyextraL632k16h16 16 16 49938 46948 4 694271 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_81 : entry false policyextraL632k16h16 16 16 46948 44048 5 650493 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_82 : entry false policyextraL632k16h16 16 16 44048 40221 5 604221 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_83 : entry false policyextraL632k16h16 16 16 40221 32033 4 535224 61392 1000000 = true := by
  decide +kernel

private theorem partextraL632k16h16_84 : entry false policyextraL632k16h16 16 16 32033 10728 4 316950 61392 1000000 = true := by
  decide +kernel

private theorem chainextraL632k16h16_85 : ChainAt false policyextraL632k16h16 16 16 10728 61392 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 10728) < 61392)

private theorem chainextraL632k16h16_17 : ChainAt false policyextraL632k16h16 16 16 57623 0 1000000 :=
  ChainAt.split (mid:=61392) (ChainAt.cons partextraL632k16h16_18 (ChainAt.cons partextraL632k16h16_19 (ChainAt.cons partextraL632k16h16_20 (ChainAt.cons partextraL632k16h16_21 (ChainAt.cons partextraL632k16h16_22 (ChainAt.cons partextraL632k16h16_23 (chainextraL632k16h16_24))))))) (ChainAt.cons partextraL632k16h16_78 (ChainAt.cons partextraL632k16h16_79 (ChainAt.cons partextraL632k16h16_80 (ChainAt.cons partextraL632k16h16_81 (ChainAt.cons partextraL632k16h16_82 (ChainAt.cons partextraL632k16h16_83 (ChainAt.cons partextraL632k16h16_84 (chainextraL632k16h16_85))))))))

private theorem chainextraL632k16h16_13 : ChainAt false policyextraL632k16h16 16 16 59108 0 1000000 :=
  ChainAt.cons partextraL632k16h16_13 (ChainAt.cons partextraL632k16h16_14 (ChainAt.cons partextraL632k16h16_15 (ChainAt.cons partextraL632k16h16_16 (chainextraL632k16h16_17))))

private theorem coverextraL632k16h16 : Covers false policyextraL632k16h16 16 16 :=
  ChainAt.cons partextraL632k16h16_0 (ChainAt.cons partextraL632k16h16_1 (ChainAt.cons partextraL632k16h16_2 (ChainAt.cons partextraL632k16h16_3 (ChainAt.cons partextraL632k16h16_4 (ChainAt.cons partextraL632k16h16_5 (ChainAt.cons partextraL632k16h16_6 (ChainAt.cons partextraL632k16h16_7 (ChainAt.cons partextraL632k16h16_8 (ChainAt.cons partextraL632k16h16_9 (ChainAt.cons partextraL632k16h16_10 (ChainAt.cons partextraL632k16h16_11 (ChainAt.cons partextraL632k16h16_12 (chainextraL632k16h16_13)))))))))))))

theorem rangeextraL632k16h16 : Section 632 639 16 16 :=
  section_of (p:=9307) (u:=100144) (P:=37603) coverextraL632k16h16 tollextraL632k16h16 gainextraL632k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
