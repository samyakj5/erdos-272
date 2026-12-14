module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 583 to 589, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP583k18h18 : Mid.Policy := ⟨583, 589, 29, 18, 10270, 99537, false⟩

private theorem gainextraP583k18h18 : WorstPoint.Gram.checkGain false 18 37095 583 7 = true := by
  decide +kernel

private theorem tollextraP583k18h18 : WorstPoint.crestToll policyextraP583k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP583k18h18_0 : entry false policyextraP583k18h18 18 18 254000 170429 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_1 : entry false policyextraP583k18h18 18 18 170429 148632 4 1655323 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_2 : entry false policyextraP583k18h18 18 18 148632 137885 4 1546115 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_3 : entry false policyextraP583k18h18 18 18 137885 132672 4 1489317 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_4 : entry false policyextraP583k18h18 18 18 132672 130122 4 1460969 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_5 : entry false policyextraP583k18h18 18 18 130122 128910 4 1446899 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_6 : entry false policyextraP583k18h18 18 18 128910 128111 4 1440163 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_7 : entry false policyextraP583k18h18 18 18 128111 127756 4 1435705 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_9 : entry false policyextraP583k18h18 18 18 127756 117391 4 1433721 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_10 : entry false policyextraP583k18h18 18 18 117391 106889 5 1374497 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_11 : entry false policyextraP583k18h18 18 18 106889 99565 5 1311757 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_12 : entry false policyextraP583k18h18 18 18 99565 95116 5 1266159 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_13 : entry false policyextraP583k18h18 18 18 95116 92352 5 1237637 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_14 : entry false policyextraP583k18h18 18 18 92352 90779 5 1219581 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_15 : entry false policyextraP583k18h18 18 18 90779 89907 5 1209185 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_16 : entry false policyextraP583k18h18 18 18 89907 89365 5 1203381 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_17 : entry false policyextraP583k18h18 18 18 89365 89005 5 1199761 0 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_19 : entry false policyextraP583k18h18 18 18 89005 84651 5 1197351 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_20 : entry false policyextraP583k18h18 18 18 84651 82109 5 1167795 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_21 : entry false policyextraP583k18h18 18 18 82109 80716 5 1150189 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_22 : entry false policyextraP583k18h18 18 18 80716 79803 5 1140425 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_23 : entry false policyextraP583k18h18 18 18 79803 79328 5 1133979 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_24 : entry false policyextraP583k18h18 18 18 79328 79080 5 1130611 0 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_26 : entry false policyextraP583k18h18 18 18 79080 72446 4 743043871890 0 37591 = true := by
  decide +kernel

private theorem partextraP583k18h18_27 : entry false policyextraP583k18h18 18 18 72446 63569 4 770833851464 0 37591 = true := by
  decide +kernel

private theorem partextraP583k18h18_28 : entry false policyextraP583k18h18 18 18 63569 51731 4 808669821184 0 37591 = true := by
  decide +kernel

private theorem partextraP583k18h18_29 : entry false policyextraP583k18h18 18 18 51731 35925 4 860359774136 0 37591 = true := by
  decide +kernel

private theorem partextraP583k18h18_30 : entry false policyextraP583k18h18 18 18 35925 12725 4 762156 0 37591 = true := by
  decide +kernel

private theorem partextraP583k18h18_31 : entry false policyextraP583k18h18 18 18 12725 0 2 455222 0 37591 = true := by
  decide +kernel

private theorem chainextraP583k18h18_27 : ChainAt false policyextraP583k18h18 18 18 72446 0 37591 :=
  ChainAt.cons partextraP583k18h18_27 (ChainAt.cons partextraP583k18h18_28 (ChainAt.cons partextraP583k18h18_29 (ChainAt.cons partextraP583k18h18_30 (ChainAt.endAt partextraP583k18h18_31))))

private theorem partextraP583k18h18_32 : entry false policyextraP583k18h18 18 18 79080 77094 4 600653664824 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_33 : entry false policyextraP583k18h18 18 18 77094 74460 4 608751656658 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_34 : entry false policyextraP583k18h18 18 18 74460 71068 4 619545645450 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_35 : entry false policyextraP583k18h18 18 18 71068 66719 4 633533630328 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_36 : entry false policyextraP583k18h18 18 18 66719 61095 4 651619609680 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_37 : entry false policyextraP583k18h18 18 18 61095 53770 4 675261580544 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_38 : entry false policyextraP583k18h18 18 18 53770 44303 4 706505537514 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_39 : entry false policyextraP583k18h18 18 18 44303 29576 4 722434 37591 75183 = true := by
  decide +kernel

private theorem partextraP583k18h18_40 : entry false policyextraP583k18h18 18 18 29576 3211 4 501250 37591 75183 = true := by
  decide +kernel

private theorem chainextraP583k18h18_41 : ChainAt false policyextraP583k18h18 18 18 3211 37591 75183 :=
  ChainAt.close (by decide +kernel : min 75183 (Maple.exteriorCost 3211) < 37591)

private theorem chainextraP583k18h18_33 : ChainAt false policyextraP583k18h18 18 18 77094 37591 75183 :=
  ChainAt.cons partextraP583k18h18_33 (ChainAt.cons partextraP583k18h18_34 (ChainAt.cons partextraP583k18h18_35 (ChainAt.cons partextraP583k18h18_36 (ChainAt.cons partextraP583k18h18_37 (ChainAt.cons partextraP583k18h18_38 (ChainAt.cons partextraP583k18h18_39 (ChainAt.cons partextraP583k18h18_40 (chainextraP583k18h18_41))))))))

private theorem chainextraP583k18h18_25 : ChainAt false policyextraP583k18h18 18 18 79080 0 75183 :=
  ChainAt.split (mid:=37591) (ChainAt.cons partextraP583k18h18_26 (chainextraP583k18h18_27)) (ChainAt.cons partextraP583k18h18_32 (chainextraP583k18h18_33))

private theorem partextraP583k18h18_42 : entry false policyextraP583k18h18 18 18 89005 85606 5 1073729 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_43 : entry false policyextraP583k18h18 18 18 85606 83529 5 1043661 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_44 : entry false policyextraP583k18h18 18 18 83529 82240 5 1024775 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_45 : entry false policyextraP583k18h18 18 18 82240 81438 5 1012847 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_46 : entry false policyextraP583k18h18 18 18 81438 80949 5 1005341 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_47 : entry false policyextraP583k18h18 18 18 80949 80617 5 1000731 75183 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_49 : entry false policyextraP583k18h18 18 18 80617 78306 5 997587 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_50 : entry false policyextraP583k18h18 18 18 78306 76798 5 975369 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_51 : entry false policyextraP583k18h18 18 18 76798 75832 5 960541 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_52 : entry false policyextraP583k18h18 18 18 75832 75210 5 950897 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_53 : entry false policyextraP583k18h18 18 18 75210 74825 5 944625 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_54 : entry false policyextraP583k18h18 18 18 74825 74537 5 940717 75183 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_56 : entry false policyextraP583k18h18 18 18 74537 70654 5 437991375772 75183 93978 = true := by
  decide +kernel

private theorem partextraP583k18h18_57 : entry false policyextraP583k18h18 18 18 70654 65544 5 453367350438 75183 93978 = true := by
  decide +kernel

private theorem partextraP583k18h18_58 : entry false policyextraP583k18h18 18 18 65544 58739 5 473779313602 75183 93978 = true := by
  decide +kernel

private theorem partextraP583k18h18_59 : entry false policyextraP583k18h18 18 18 58739 49564 5 501293256466 75183 93978 = true := by
  decide +kernel

private theorem partextraP583k18h18_60 : entry false policyextraP583k18h18 18 18 49564 36634 5 539011156162 75183 93978 = true := by
  decide +kernel

private theorem partextraP583k18h18_61 : entry false policyextraP583k18h18 18 18 36634 9644 5 593454833202 75183 93978 = true := by
  decide +kernel

private theorem chainextraP583k18h18_62 : ChainAt false policyextraP583k18h18 18 18 9644 75183 93978 :=
  ChainAt.close (by decide +kernel : min 93978 (Maple.exteriorCost 9644) < 75183)

private theorem partextraP583k18h18_63 : entry false policyextraP583k18h18 18 18 74537 72241 5 369107251060 93978 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_64 : entry false policyextraP583k18h18 18 18 72241 69209 5 378099232896 93978 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_65 : entry false policyextraP583k18h18 18 18 69209 65130 5 390037207170 93978 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_66 : entry false policyextraP583k18h18 18 18 65130 59588 5 406207168762 93978 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_67 : entry false policyextraP583k18h18 18 18 59588 51782 5 428389107080 93978 112774 = true := by
  decide +kernel

private theorem partextraP583k18h18_68 : entry false policyextraP583k18h18 18 18 51782 39295 5 526644 93978 112774 = true := by
  decide +kernel

private theorem chainextraP583k18h18_69 : ChainAt false policyextraP583k18h18 18 18 39295 93978 112774 :=
  ChainAt.close (by decide +kernel : min 112774 (Maple.exteriorCost 39295) < 93978)

private theorem chainextraP583k18h18_55 : ChainAt false policyextraP583k18h18 18 18 74537 75183 112774 :=
  ChainAt.split (mid:=93978) (ChainAt.cons partextraP583k18h18_56 (ChainAt.cons partextraP583k18h18_57 (ChainAt.cons partextraP583k18h18_58 (ChainAt.cons partextraP583k18h18_59 (ChainAt.cons partextraP583k18h18_60 (ChainAt.cons partextraP583k18h18_61 (chainextraP583k18h18_62))))))) (ChainAt.cons partextraP583k18h18_63 (ChainAt.cons partextraP583k18h18_64 (ChainAt.cons partextraP583k18h18_65 (ChainAt.cons partextraP583k18h18_66 (ChainAt.cons partextraP583k18h18_67 (ChainAt.cons partextraP583k18h18_68 (chainextraP583k18h18_69)))))))

private theorem chainextraP583k18h18_50 : ChainAt false policyextraP583k18h18 18 18 78306 75183 112774 :=
  ChainAt.cons partextraP583k18h18_50 (ChainAt.cons partextraP583k18h18_51 (ChainAt.cons partextraP583k18h18_52 (ChainAt.cons partextraP583k18h18_53 (ChainAt.cons partextraP583k18h18_54 (chainextraP583k18h18_55)))))

private theorem partextraP583k18h18_70 : entry false policyextraP583k18h18 18 18 80617 77340 5 891783 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_71 : entry false policyextraP583k18h18 18 18 77340 75021 5 850935 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_72 : entry false policyextraP583k18h18 18 18 75021 73192 5 820325 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_73 : entry false policyextraP583k18h18 18 18 73192 71881 5 795017 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_74 : entry false policyextraP583k18h18 18 18 71881 70883 5 776153 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_75 : entry false policyextraP583k18h18 18 18 70883 70012 5 761347 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_76 : entry false policyextraP583k18h18 18 18 70012 69287 5 748079 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_77 : entry false policyextraP583k18h18 18 18 69287 68699 5 736769 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_78 : entry false policyextraP583k18h18 18 18 68699 68099 5 727409 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_79 : entry false policyextraP583k18h18 18 18 68099 67280 5 717672 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_80 : entry false policyextraP583k18h18 18 18 67280 65819 5 704060 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_81 : entry false policyextraP583k18h18 18 18 65819 63108 5 678752 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_82 : entry false policyextraP583k18h18 18 18 63108 58040 5 627554 112774 150366 = true := by
  decide +kernel

private theorem partextraP583k18h18_83 : entry false policyextraP583k18h18 18 18 58040 46991 5 365694873308 112774 150366 = true := by
  decide +kernel

private theorem chainextraP583k18h18_84 : ChainAt false policyextraP583k18h18 18 18 46991 112774 150366 :=
  ChainAt.close (by decide +kernel : min 150366 (Maple.exteriorCost 46991) < 112774)

private theorem chainextraP583k18h18_71 : ChainAt false policyextraP583k18h18 18 18 77340 112774 150366 :=
  ChainAt.cons partextraP583k18h18_71 (ChainAt.cons partextraP583k18h18_72 (ChainAt.cons partextraP583k18h18_73 (ChainAt.cons partextraP583k18h18_74 (ChainAt.cons partextraP583k18h18_75 (ChainAt.cons partextraP583k18h18_76 (ChainAt.cons partextraP583k18h18_77 (ChainAt.cons partextraP583k18h18_78 (ChainAt.cons partextraP583k18h18_79 (ChainAt.cons partextraP583k18h18_80 (ChainAt.cons partextraP583k18h18_81 (ChainAt.cons partextraP583k18h18_82 (ChainAt.cons partextraP583k18h18_83 (chainextraP583k18h18_84)))))))))))))

private theorem chainextraP583k18h18_48 : ChainAt false policyextraP583k18h18 18 18 80617 75183 150366 :=
  ChainAt.split (mid:=112774) (ChainAt.cons partextraP583k18h18_49 (chainextraP583k18h18_50)) (ChainAt.cons partextraP583k18h18_70 (chainextraP583k18h18_71))

private theorem chainextraP583k18h18_18 : ChainAt false policyextraP583k18h18 18 18 89005 0 150366 :=
  ChainAt.split (mid:=75183) (ChainAt.cons partextraP583k18h18_19 (ChainAt.cons partextraP583k18h18_20 (ChainAt.cons partextraP583k18h18_21 (ChainAt.cons partextraP583k18h18_22 (ChainAt.cons partextraP583k18h18_23 (ChainAt.cons partextraP583k18h18_24 (chainextraP583k18h18_25))))))) (ChainAt.cons partextraP583k18h18_42 (ChainAt.cons partextraP583k18h18_43 (ChainAt.cons partextraP583k18h18_44 (ChainAt.cons partextraP583k18h18_45 (ChainAt.cons partextraP583k18h18_46 (ChainAt.cons partextraP583k18h18_47 (chainextraP583k18h18_48)))))))

private theorem chainextraP583k18h18_13 : ChainAt false policyextraP583k18h18 18 18 95116 0 150366 :=
  ChainAt.cons partextraP583k18h18_13 (ChainAt.cons partextraP583k18h18_14 (ChainAt.cons partextraP583k18h18_15 (ChainAt.cons partextraP583k18h18_16 (ChainAt.cons partextraP583k18h18_17 (chainextraP583k18h18_18)))))

private theorem partextraP583k18h18_85 : entry false policyextraP583k18h18 18 18 127756 115138 5 1269933 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_86 : entry false policyextraP583k18h18 18 18 115138 104764 5 1158971 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_87 : entry false policyextraP583k18h18 18 18 104764 95941 5 1055557 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_88 : entry false policyextraP583k18h18 18 18 95941 88261 5 954787 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_89 : entry false policyextraP583k18h18 18 18 88261 81226 5 852171 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_90 : entry false policyextraP583k18h18 18 18 81226 74104 5 737317 150366 1000000 = true := by
  decide +kernel

private theorem partextraP583k18h18_91 : entry false policyextraP583k18h18 18 18 74104 65435 5 575245 150366 1000000 = true := by
  decide +kernel

private theorem chainextraP583k18h18_92 : ChainAt false policyextraP583k18h18 18 18 65435 150366 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 65435) < 150366)

private theorem chainextraP583k18h18_89 : ChainAt false policyextraP583k18h18 18 18 88261 150366 1000000 :=
  ChainAt.cons partextraP583k18h18_89 (ChainAt.cons partextraP583k18h18_90 (ChainAt.cons partextraP583k18h18_91 (chainextraP583k18h18_92)))

private theorem chainextraP583k18h18_8 : ChainAt false policyextraP583k18h18 18 18 127756 0 1000000 :=
  ChainAt.split (mid:=150366) (ChainAt.cons partextraP583k18h18_9 (ChainAt.cons partextraP583k18h18_10 (ChainAt.cons partextraP583k18h18_11 (ChainAt.cons partextraP583k18h18_12 (chainextraP583k18h18_13))))) (ChainAt.cons partextraP583k18h18_85 (ChainAt.cons partextraP583k18h18_86 (ChainAt.cons partextraP583k18h18_87 (ChainAt.cons partextraP583k18h18_88 (chainextraP583k18h18_89)))))

private theorem coverextraP583k18h18 : Covers false policyextraP583k18h18 18 18 :=
  ChainAt.cons partextraP583k18h18_0 (ChainAt.cons partextraP583k18h18_1 (ChainAt.cons partextraP583k18h18_2 (ChainAt.cons partextraP583k18h18_3 (ChainAt.cons partextraP583k18h18_4 (ChainAt.cons partextraP583k18h18_5 (ChainAt.cons partextraP583k18h18_6 (ChainAt.cons partextraP583k18h18_7 (chainextraP583k18h18_8))))))))

theorem rangeextraP583k18h18 : Section false 583 589 18 18 :=
  section_of (k:=18) (H:=18) (N:=583) (M:=589) (p:=10270) (u:=99537) (P:=37095) coverextraP583k18h18 tollextraP583k18h18 gainextraP583k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
