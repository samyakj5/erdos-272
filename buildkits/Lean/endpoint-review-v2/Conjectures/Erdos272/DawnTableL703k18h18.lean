module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 703 to 714, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL703k18h18 : Mid.Policy := ⟨703, 714, 8, 5, 8986, 100796, false⟩

private theorem gainL703k18h18 : WorstPoint.Gram.checkGain true 17 43709 703 12 = true := by
  decide +kernel

private theorem tollL703k18h18 : WorstPoint.hitToll policyL703k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL703k18h18_0 : entry false policyL703k18h18 18 18 254000 139669 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_1 : entry false policyL703k18h18 18 18 139669 117874 4 1498095 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_2 : entry false policyL703k18h18 18 18 117874 101313 4 1376513 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_3 : entry false policyL703k18h18 18 18 101313 90888 4 1276391 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_4 : entry false policyL703k18h18 18 18 90888 84758 4 1209107 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_5 : entry false policyL703k18h18 18 18 84758 81206 4 1167731 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_6 : entry false policyL703k18h18 18 18 81206 78889 4 1143069 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_7 : entry false policyL703k18h18 18 18 78889 77397 4 1126689 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_8 : entry false policyL703k18h18 18 18 77397 76431 5 1116015 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_9 : entry false policyL703k18h18 18 18 76431 75838 5 1109049 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_10 : entry false policyL703k18h18 18 18 75838 75410 5 1104751 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_11 : entry false policyL703k18h18 18 18 75410 75162 5 1101637 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_12 : entry false policyL703k18h18 18 18 75162 74932 5 1099829 0 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_14 : entry false policyL703k18h18 18 18 74932 70213 5 1098151 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_15 : entry false policyL703k18h18 18 18 70213 67135 5 1063111 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_16 : entry false policyL703k18h18 18 18 67135 65307 5 1039619 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_17 : entry false policyL703k18h18 18 18 65307 64273 5 1025411 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_18 : entry false policyL703k18h18 18 18 64273 63416 5 1017287 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_19 : entry false policyL703k18h18 18 18 63416 62863 5 1010503 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_20 : entry false policyL703k18h18 18 18 62863 62558 5 1006101 0 81589 = true := by
  decide +kernel

private theorem partL703k18h18_22 : entry false policyL703k18h18 18 18 62558 60009 5 1003665 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_23 : entry false policyL703k18h18 18 18 60009 58498 5 983071 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_24 : entry false policyL703k18h18 18 18 58498 57528 5 970657 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_25 : entry false policyL703k18h18 18 18 57528 56785 5 962601 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_26 : entry false policyL703k18h18 18 18 56785 55888 4 956386 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_27 : entry false policyL703k18h18 18 18 55888 54270 4 948826 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_28 : entry false policyL703k18h18 18 18 54270 51352 4 935038 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_29 : entry false policyL703k18h18 18 18 51352 45975 4 909640 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_30 : entry false policyL703k18h18 18 18 45975 35968 4 860872 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_31 : entry false policyL703k18h18 18 18 35968 16699 4 761810 0 40794 = true := by
  decide +kernel

private theorem partL703k18h18_32 : entry false policyL703k18h18 18 18 16699 0 2 520100 0 40794 = true := by
  decide +kernel

private theorem chainL703k18h18_27 : ChainAt false policyL703k18h18 18 18 55888 0 40794 :=
  ChainAt.cons partL703k18h18_27 (ChainAt.cons partL703k18h18_28 (ChainAt.cons partL703k18h18_29 (ChainAt.cons partL703k18h18_30 (ChainAt.cons partL703k18h18_31 (ChainAt.endAt partL703k18h18_32)))))

private theorem partL703k18h18_33 : entry false policyL703k18h18 18 18 62558 61625 5 1003665 40794 81589 = true := by
  decide +kernel

private theorem partL703k18h18_34 : entry false policyL703k18h18 18 18 61625 61078 5 996177 40794 81589 = true := by
  decide +kernel

private theorem partL703k18h18_35 : entry false policyL703k18h18 18 18 61078 60751 5 991761 40794 81589 = true := by
  decide +kernel

private theorem partL703k18h18_36 : entry false policyL703k18h18 18 18 60751 60517 5 989111 40794 81589 = true := by
  decide +kernel

private theorem partL703k18h18_38 : entry false policyL703k18h18 18 18 60517 58973 5 987211 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_39 : entry false policyL703k18h18 18 18 58973 57949 5 974577 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_40 : entry false policyL703k18h18 18 18 57949 57109 4 966104 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_41 : entry false policyL703k18h18 18 18 57109 55595 4 959100 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_42 : entry false policyL703k18h18 18 18 55595 52859 4 946344 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_43 : entry false policyL703k18h18 18 18 52859 47872 4 922844 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_44 : entry false policyL703k18h18 18 18 47872 38700 4 878388 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_45 : entry false policyL703k18h18 18 18 38700 21414 4 790094 40794 61191 = true := by
  decide +kernel

private theorem partL703k18h18_46 : entry false policyL703k18h18 18 18 21414 0 3 588542 40794 61191 = true := by
  decide +kernel

private theorem chainL703k18h18_38 : ChainAt false policyL703k18h18 18 18 60517 40794 61191 :=
  ChainAt.cons partL703k18h18_38 (ChainAt.cons partL703k18h18_39 (ChainAt.cons partL703k18h18_40 (ChainAt.cons partL703k18h18_41 (ChainAt.cons partL703k18h18_42 (ChainAt.cons partL703k18h18_43 (ChainAt.cons partL703k18h18_44 (ChainAt.cons partL703k18h18_45 (ChainAt.endAt partL703k18h18_46))))))))

private theorem partL703k18h18_47 : entry false policyL703k18h18 18 18 60517 59410 5 987211 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_48 : entry false policyL703k18h18 18 18 59410 58647 5 978169 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_49 : entry false policyL703k18h18 18 18 58647 58068 5 971887 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_50 : entry false policyL703k18h18 18 18 58068 57154 4 967094 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_51 : entry false policyL703k18h18 18 18 57154 55500 4 959478 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_52 : entry false policyL703k18h18 18 18 55500 52512 4 945538 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_53 : entry false policyL703k18h18 18 18 52512 47034 4 919820 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_54 : entry false policyL703k18h18 18 18 47034 36852 4 870694 61191 81589 = true := by
  decide +kernel

private theorem partL703k18h18_55 : entry false policyL703k18h18 18 18 36852 16708 4 771076 61191 81589 = true := by
  decide +kernel

private theorem chainL703k18h18_56 : ChainAt false policyL703k18h18 18 18 16708 61191 81589 :=
  ChainAt.close (by decide +kernel : min 81589 (Maple.exteriorCost 16708) < 61191)

private theorem chainL703k18h18_47 : ChainAt false policyL703k18h18 18 18 60517 61191 81589 :=
  ChainAt.cons partL703k18h18_47 (ChainAt.cons partL703k18h18_48 (ChainAt.cons partL703k18h18_49 (ChainAt.cons partL703k18h18_50 (ChainAt.cons partL703k18h18_51 (ChainAt.cons partL703k18h18_52 (ChainAt.cons partL703k18h18_53 (ChainAt.cons partL703k18h18_54 (ChainAt.cons partL703k18h18_55 (chainL703k18h18_56)))))))))

private theorem chainL703k18h18_37 : ChainAt false policyL703k18h18 18 18 60517 40794 81589 :=
  ChainAt.split (mid:=61191) (chainL703k18h18_38) (chainL703k18h18_47)

private theorem chainL703k18h18_21 : ChainAt false policyL703k18h18 18 18 62558 0 81589 :=
  ChainAt.split (mid:=40794) (ChainAt.cons partL703k18h18_22 (ChainAt.cons partL703k18h18_23 (ChainAt.cons partL703k18h18_24 (ChainAt.cons partL703k18h18_25 (ChainAt.cons partL703k18h18_26 (chainL703k18h18_27)))))) (ChainAt.cons partL703k18h18_33 (ChainAt.cons partL703k18h18_34 (ChainAt.cons partL703k18h18_35 (ChainAt.cons partL703k18h18_36 (chainL703k18h18_37)))))

private theorem partL703k18h18_57 : entry false policyL703k18h18 18 18 74932 73275 5 1098151 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_58 : entry false policyL703k18h18 18 18 73275 72038 5 1085977 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_59 : entry false policyL703k18h18 18 18 72038 70925 5 1076797 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_60 : entry false policyL703k18h18 18 18 70925 69900 5 1068471 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_61 : entry false policyL703k18h18 18 18 69900 69068 5 1060747 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_62 : entry false policyL703k18h18 18 18 69068 68458 5 1054433 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_63 : entry false policyL703k18h18 18 18 68458 68041 5 1049781 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_64 : entry false policyL703k18h18 18 18 68041 67616 5 1046589 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_65 : entry false policyL703k18h18 18 18 67616 67251 5 1043325 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_66 : entry false policyL703k18h18 18 18 67251 66965 5 1040513 81589 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_68 : entry false policyL703k18h18 18 18 66965 64962 5 1038305 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_69 : entry false policyL703k18h18 18 18 64962 63724 5 1022707 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_70 : entry false policyL703k18h18 18 18 63724 62550 5 1012947 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_71 : entry false policyL703k18h18 18 18 62550 61688 5 1003601 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_72 : entry false policyL703k18h18 18 18 61688 61153 5 996685 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_73 : entry false policyL703k18h18 18 18 61153 60742 5 992367 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_74 : entry false policyL703k18h18 18 18 60742 60450 5 989037 81589 112969 = true := by
  decide +kernel

private theorem partL703k18h18_76 : entry false policyL703k18h18 18 18 60450 58986 5 986665 81589 97279 = true := by
  decide +kernel

private theorem partL703k18h18_77 : entry false policyL703k18h18 18 18 58986 57884 5 974683 81589 97279 = true := by
  decide +kernel

private theorem partL703k18h18_78 : entry false policyL703k18h18 18 18 57884 56045 4 965564 81589 97279 = true := by
  decide +kernel

private theorem partL703k18h18_79 : entry false policyL703k18h18 18 18 56045 52672 4 950154 81589 97279 = true := by
  decide +kernel

private theorem partL703k18h18_80 : entry false policyL703k18h18 18 18 52672 46390 4 921216 81589 97279 = true := by
  decide +kernel

private theorem partL703k18h18_81 : entry false policyL703k18h18 18 18 46390 34399 4 864734 81589 97279 = true := by
  decide +kernel

private theorem chainL703k18h18_82 : ChainAt false policyL703k18h18 18 18 34399 81589 97279 :=
  ChainAt.close (by decide +kernel : min 97279 (Maple.exteriorCost 34399) < 81589)

private theorem partL703k18h18_83 : entry false policyL703k18h18 18 18 60450 58631 5 986665 97279 112969 = true := by
  decide +kernel

private theorem partL703k18h18_84 : entry false policyL703k18h18 18 18 58631 56725 4 971754 97279 112969 = true := by
  decide +kernel

private theorem partL703k18h18_85 : entry false policyL703k18h18 18 18 56725 53135 4 955882 97279 112969 = true := by
  decide +kernel

private theorem partL703k18h18_86 : entry false policyL703k18h18 18 18 53135 46254 4 925242 97279 112969 = true := by
  decide +kernel

private theorem chainL703k18h18_87 : ChainAt false policyL703k18h18 18 18 46254 97279 112969 :=
  ChainAt.close (by decide +kernel : min 112969 (Maple.exteriorCost 46254) < 97279)

private theorem chainL703k18h18_75 : ChainAt false policyL703k18h18 18 18 60450 81589 112969 :=
  ChainAt.split (mid:=97279) (ChainAt.cons partL703k18h18_76 (ChainAt.cons partL703k18h18_77 (ChainAt.cons partL703k18h18_78 (ChainAt.cons partL703k18h18_79 (ChainAt.cons partL703k18h18_80 (ChainAt.cons partL703k18h18_81 (chainL703k18h18_82))))))) (ChainAt.cons partL703k18h18_83 (ChainAt.cons partL703k18h18_84 (ChainAt.cons partL703k18h18_85 (ChainAt.cons partL703k18h18_86 (chainL703k18h18_87)))))

private theorem chainL703k18h18_70 : ChainAt false policyL703k18h18 18 18 63724 81589 112969 :=
  ChainAt.cons partL703k18h18_70 (ChainAt.cons partL703k18h18_71 (ChainAt.cons partL703k18h18_72 (ChainAt.cons partL703k18h18_73 (ChainAt.cons partL703k18h18_74 (chainL703k18h18_75)))))

private theorem partL703k18h18_88 : entry false policyL703k18h18 18 18 66965 64513 5 1038305 112969 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_89 : entry false policyL703k18h18 18 18 64513 61923 5 1019179 112969 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_90 : entry false policyL703k18h18 18 18 61923 59078 5 998575 112969 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_91 : entry false policyL703k18h18 18 18 59078 55893 5 975441 112969 1000000 = true := by
  decide +kernel

private theorem partL703k18h18_92 : entry false policyL703k18h18 18 18 55893 49325 4 948870 112969 1000000 = true := by
  decide +kernel

private theorem chainL703k18h18_93 : ChainAt false policyL703k18h18 18 18 49325 112969 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 49325) < 112969)

private theorem chainL703k18h18_90 : ChainAt false policyL703k18h18 18 18 61923 112969 1000000 :=
  ChainAt.cons partL703k18h18_90 (ChainAt.cons partL703k18h18_91 (ChainAt.cons partL703k18h18_92 (chainL703k18h18_93)))

private theorem chainL703k18h18_67 : ChainAt false policyL703k18h18 18 18 66965 81589 1000000 :=
  ChainAt.split (mid:=112969) (ChainAt.cons partL703k18h18_68 (ChainAt.cons partL703k18h18_69 (chainL703k18h18_70))) (ChainAt.cons partL703k18h18_88 (ChainAt.cons partL703k18h18_89 (chainL703k18h18_90)))

private theorem chainL703k18h18_13 : ChainAt false policyL703k18h18 18 18 74932 0 1000000 :=
  ChainAt.split (mid:=81589) (ChainAt.cons partL703k18h18_14 (ChainAt.cons partL703k18h18_15 (ChainAt.cons partL703k18h18_16 (ChainAt.cons partL703k18h18_17 (ChainAt.cons partL703k18h18_18 (ChainAt.cons partL703k18h18_19 (ChainAt.cons partL703k18h18_20 (chainL703k18h18_21)))))))) (ChainAt.cons partL703k18h18_57 (ChainAt.cons partL703k18h18_58 (ChainAt.cons partL703k18h18_59 (ChainAt.cons partL703k18h18_60 (ChainAt.cons partL703k18h18_61 (ChainAt.cons partL703k18h18_62 (ChainAt.cons partL703k18h18_63 (ChainAt.cons partL703k18h18_64 (ChainAt.cons partL703k18h18_65 (ChainAt.cons partL703k18h18_66 (chainL703k18h18_67)))))))))))

private theorem coverL703k18h18 : Covers false policyL703k18h18 18 18 :=
  ChainAt.cons partL703k18h18_0 (ChainAt.cons partL703k18h18_1 (ChainAt.cons partL703k18h18_2 (ChainAt.cons partL703k18h18_3 (ChainAt.cons partL703k18h18_4 (ChainAt.cons partL703k18h18_5 (ChainAt.cons partL703k18h18_6 (ChainAt.cons partL703k18h18_7 (ChainAt.cons partL703k18h18_8 (ChainAt.cons partL703k18h18_9 (ChainAt.cons partL703k18h18_10 (ChainAt.cons partL703k18h18_11 (ChainAt.cons partL703k18h18_12 (chainL703k18h18_13)))))))))))))

theorem rangeL703k18h18 : Section 703 714 18 18 :=
  section_of (p:=8986) (u:=100796) (P:=43709) coverL703k18h18 tollL703k18h18 gainL703k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
