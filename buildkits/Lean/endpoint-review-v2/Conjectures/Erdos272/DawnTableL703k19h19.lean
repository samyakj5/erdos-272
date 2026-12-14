module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 703 to 708, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL703k19h19 : Mid.Policy := ⟨703, 708, 8, 5, 9409, 101927, false⟩

private theorem gainL703k19h19 : WorstPoint.Gram.checkGain true 18 46556 703 6 = true := by
  decide +kernel

private theorem tollL703k19h19 : WorstPoint.hitToll policyL703k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL703k19h19_0 : entry false policyL703k19h19 19 19 254000 143664 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_1 : entry false policyL703k19h19 19 19 143664 124789 4 1519323 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_2 : entry false policyL703k19h19 19 19 124789 112223 5 1416221 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_3 : entry false policyL703k19h19 19 19 112223 102056 5 1343191 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_4 : entry false policyL703k19h19 19 19 102056 95561 5 1281051 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_5 : entry false policyL703k19h19 19 19 95561 91341 5 1239719 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_6 : entry false policyL703k19h19 19 19 91341 88675 5 1212109 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_7 : entry false policyL703k19h19 19 19 88675 86876 5 1194335 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_8 : entry false policyL703k19h19 19 19 86876 85673 5 1182191 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_9 : entry false policyL703k19h19 19 19 85673 84947 5 1174001 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_10 : entry false policyL703k19h19 19 19 84947 84532 5 1169029 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_11 : entry false policyL703k19h19 19 19 84532 84312 5 1166177 0 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_13 : entry false policyL703k19h19 19 19 84312 79336 5 1164663 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_14 : entry false policyL703k19h19 19 19 79336 76717 5 1129867 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_15 : entry false policyL703k19h19 19 19 76717 75431 5 1111115 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_16 : entry false policyL703k19h19 19 19 75431 74627 5 1101791 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_17 : entry false policyL703k19h19 19 19 74627 74221 5 1095919 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_18 : entry false policyL703k19h19 19 19 74221 73953 5 1092943 0 92952 = true := by
  decide +kernel

private theorem partL703k19h19_20 : entry false policyL703k19h19 19 19 73953 71271 5 1090975 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_21 : entry false policyL703k19h19 19 19 71271 68217 4 1071066 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_22 : entry false policyL703k19h19 19 19 68217 63238 4 1047936 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_23 : entry false policyL703k19h19 19 19 63238 55314 4 1009088 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_24 : entry false policyL703k19h19 19 19 55314 42412 4 943958 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_25 : entry false policyL703k19h19 19 19 42412 20936 4 826968 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_26 : entry false policyL703k19h19 19 19 20936 0 3 581972 0 46476 = true := by
  decide +kernel

private theorem partL703k19h19_27 : entry false policyL703k19h19 19 19 73953 73252 5 1090975 46476 92952 = true := by
  decide +kernel

private theorem partL703k19h19_28 : entry false policyL703k19h19 19 19 73252 72899 5 1085807 46476 92952 = true := by
  decide +kernel

private theorem partL703k19h19_30 : entry false policyL703k19h19 19 19 72899 71136 5 1083195 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_31 : entry false policyL703k19h19 19 19 71136 68617 4 1070054 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_32 : entry false policyL703k19h19 19 19 68617 64540 4 1050994 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_33 : entry false policyL703k19h19 19 19 64540 58073 4 1019390 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_34 : entry false policyL703k19h19 19 19 58073 47690 4 967134 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_35 : entry false policyL703k19h19 19 19 47690 30727 4 876722 46476 69714 = true := by
  decide +kernel

private theorem partL703k19h19_36 : entry false policyL703k19h19 19 19 30727 520 4 704366 46476 69714 = true := by
  decide +kernel

private theorem chainL703k19h19_37 : ChainAt false policyL703k19h19 19 19 520 46476 69714 :=
  ChainAt.close (by decide +kernel : min 69714 (Maple.exteriorCost 520) < 46476)

private theorem chainL703k19h19_34 : ChainAt false policyL703k19h19 19 19 58073 46476 69714 :=
  ChainAt.cons partL703k19h19_34 (ChainAt.cons partL703k19h19_35 (ChainAt.cons partL703k19h19_36 (chainL703k19h19_37)))

private theorem partL703k19h19_38 : entry false policyL703k19h19 19 19 72899 71919 5 1083195 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_39 : entry false policyL703k19h19 19 19 71919 70650 4 1075910 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_40 : entry false policyL703k19h19 19 19 70650 68621 4 1066404 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_41 : entry false policyL703k19h19 19 19 68621 65316 4 1051026 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_42 : entry false policyL703k19h19 19 19 65316 60136 4 1025480 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_43 : entry false policyL703k19h19 19 19 60136 51890 4 984106 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_44 : entry false policyL703k19h19 19 19 51890 38483 4 914376 69714 92952 = true := by
  decide +kernel

private theorem partL703k19h19_45 : entry false policyL703k19h19 19 19 38483 14032 4 787884 69714 92952 = true := by
  decide +kernel

private theorem chainL703k19h19_46 : ChainAt false policyL703k19h19 19 19 14032 69714 92952 :=
  ChainAt.close (by decide +kernel : min 92952 (Maple.exteriorCost 14032) < 69714)

private theorem chainL703k19h19_42 : ChainAt false policyL703k19h19 19 19 65316 69714 92952 :=
  ChainAt.cons partL703k19h19_42 (ChainAt.cons partL703k19h19_43 (ChainAt.cons partL703k19h19_44 (ChainAt.cons partL703k19h19_45 (chainL703k19h19_46))))

private theorem chainL703k19h19_29 : ChainAt false policyL703k19h19 19 19 72899 46476 92952 :=
  ChainAt.split (mid:=69714) (ChainAt.cons partL703k19h19_30 (ChainAt.cons partL703k19h19_31 (ChainAt.cons partL703k19h19_32 (ChainAt.cons partL703k19h19_33 (chainL703k19h19_34))))) (ChainAt.cons partL703k19h19_38 (ChainAt.cons partL703k19h19_39 (ChainAt.cons partL703k19h19_40 (ChainAt.cons partL703k19h19_41 (chainL703k19h19_42)))))

private theorem chainL703k19h19_19 : ChainAt false policyL703k19h19 19 19 73953 0 92952 :=
  ChainAt.split (mid:=46476) (ChainAt.cons partL703k19h19_20 (ChainAt.cons partL703k19h19_21 (ChainAt.cons partL703k19h19_22 (ChainAt.cons partL703k19h19_23 (ChainAt.cons partL703k19h19_24 (ChainAt.cons partL703k19h19_25 (ChainAt.endAt partL703k19h19_26))))))) (ChainAt.cons partL703k19h19_27 (ChainAt.cons partL703k19h19_28 (chainL703k19h19_29)))

private theorem chainL703k19h19_13 : ChainAt false policyL703k19h19 19 19 84312 0 92952 :=
  ChainAt.cons partL703k19h19_13 (ChainAt.cons partL703k19h19_14 (ChainAt.cons partL703k19h19_15 (ChainAt.cons partL703k19h19_16 (ChainAt.cons partL703k19h19_17 (ChainAt.cons partL703k19h19_18 (chainL703k19h19_19))))))

private theorem partL703k19h19_47 : entry false policyL703k19h19 19 19 84312 82995 5 1164663 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_48 : entry false policyL703k19h19 19 19 82995 81998 5 1155557 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_49 : entry false policyL703k19h19 19 19 81998 81325 5 1148613 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_50 : entry false policyL703k19h19 19 19 81325 80909 5 1143903 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_51 : entry false policyL703k19h19 19 19 80909 80479 5 1140983 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_52 : entry false policyL703k19h19 19 19 80479 80223 5 1137955 92952 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_54 : entry false policyL703k19h19 19 19 80223 77931 5 1136149 92952 134436 = true := by
  decide +kernel

private theorem partL703k19h19_55 : entry false policyL703k19h19 19 19 77931 76784 5 1119847 92952 134436 = true := by
  decide +kernel

private theorem partL703k19h19_56 : entry false policyL703k19h19 19 19 76784 76105 5 1111599 92952 134436 = true := by
  decide +kernel

private theorem partL703k19h19_57 : entry false policyL703k19h19 19 19 76105 75751 5 1106687 92952 134436 = true := by
  decide +kernel

private theorem partL703k19h19_58 : entry false policyL703k19h19 19 19 75751 75377 5 1104117 92952 134436 = true := by
  decide +kernel

private theorem partL703k19h19_60 : entry false policyL703k19h19 19 19 75377 73826 5 1101397 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_61 : entry false policyL703k19h19 19 19 73826 72792 5 1090039 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_62 : entry false policyL703k19h19 19 19 72792 72120 5 1082401 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_63 : entry false policyL703k19h19 19 19 72120 71372 4 1077408 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_64 : entry false policyL703k19h19 19 19 71372 70216 4 1071822 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_65 : entry false policyL703k19h19 19 19 70216 68229 4 1063134 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_66 : entry false policyL703k19h19 19 19 68229 65104 4 1048028 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_67 : entry false policyL703k19h19 19 19 65104 60202 4 1023820 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_68 : entry false policyL703k19h19 19 19 60202 52309 4 984644 92952 113694 = true := by
  decide +kernel

private theorem partL703k19h19_69 : entry false policyL703k19h19 19 19 52309 38883 4 918048 92952 113694 = true := by
  decide +kernel

private theorem chainL703k19h19_70 : ChainAt false policyL703k19h19 19 19 38883 92952 113694 :=
  ChainAt.close (by decide +kernel : min 113694 (Maple.exteriorCost 38883) < 92952)

private theorem chainL703k19h19_61 : ChainAt false policyL703k19h19 19 19 73826 92952 113694 :=
  ChainAt.cons partL703k19h19_61 (ChainAt.cons partL703k19h19_62 (ChainAt.cons partL703k19h19_63 (ChainAt.cons partL703k19h19_64 (ChainAt.cons partL703k19h19_65 (ChainAt.cons partL703k19h19_66 (ChainAt.cons partL703k19h19_67 (ChainAt.cons partL703k19h19_68 (ChainAt.cons partL703k19h19_69 (chainL703k19h19_70)))))))))

private theorem partL703k19h19_71 : entry false policyL703k19h19 19 19 75377 74038 5 1101397 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_72 : entry false policyL703k19h19 19 19 74038 73098 5 1091599 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_73 : entry false policyL703k19h19 19 19 73098 72482 5 1084667 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_74 : entry false policyL703k19h19 19 19 72482 71976 5 1080101 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_75 : entry false policyL703k19h19 19 19 71976 71466 4 1076334 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_76 : entry false policyL703k19h19 19 19 71466 70633 4 1072526 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_77 : entry false policyL703k19h19 19 19 70633 69289 4 1066276 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_78 : entry false policyL703k19h19 19 19 69289 66969 4 1056114 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_79 : entry false policyL703k19h19 19 19 66969 63270 4 1038336 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_80 : entry false policyL703k19h19 19 19 63270 57238 4 1009342 113694 134436 = true := by
  decide +kernel

private theorem partL703k19h19_81 : entry false policyL703k19h19 19 19 57238 45852 4 960180 113694 134436 = true := by
  decide +kernel

private theorem chainL703k19h19_82 : ChainAt false policyL703k19h19 19 19 45852 113694 134436 :=
  ChainAt.close (by decide +kernel : min 134436 (Maple.exteriorCost 45852) < 113694)

private theorem chainL703k19h19_72 : ChainAt false policyL703k19h19 19 19 74038 113694 134436 :=
  ChainAt.cons partL703k19h19_72 (ChainAt.cons partL703k19h19_73 (ChainAt.cons partL703k19h19_74 (ChainAt.cons partL703k19h19_75 (ChainAt.cons partL703k19h19_76 (ChainAt.cons partL703k19h19_77 (ChainAt.cons partL703k19h19_78 (ChainAt.cons partL703k19h19_79 (ChainAt.cons partL703k19h19_80 (ChainAt.cons partL703k19h19_81 (chainL703k19h19_82))))))))))

private theorem chainL703k19h19_59 : ChainAt false policyL703k19h19 19 19 75377 92952 134436 :=
  ChainAt.split (mid:=113694) (ChainAt.cons partL703k19h19_60 (chainL703k19h19_61)) (ChainAt.cons partL703k19h19_71 (chainL703k19h19_72))

private theorem partL703k19h19_83 : entry false policyL703k19h19 19 19 80223 78237 5 1136149 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_84 : entry false policyL703k19h19 19 19 78237 76757 5 1122037 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_85 : entry false policyL703k19h19 19 19 76757 75525 5 1111405 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_86 : entry false policyL703k19h19 19 19 75525 74327 5 1102475 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_87 : entry false policyL703k19h19 19 19 74327 73142 5 1093721 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_88 : entry false policyL703k19h19 19 19 73142 72121 5 1084993 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_89 : entry false policyL703k19h19 19 19 72121 71054 5 1077417 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_90 : entry false policyL703k19h19 19 19 71054 69540 4 1069440 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_91 : entry false policyL703k19h19 19 19 69540 66605 4 1058018 134436 1000000 = true := by
  decide +kernel

private theorem partL703k19h19_92 : entry false policyL703k19h19 19 19 66605 61048 5 1035518 134436 1000000 = true := by
  decide +kernel

private theorem chainL703k19h19_93 : ChainAt false policyL703k19h19 19 19 61048 134436 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 61048) < 134436)

private theorem chainL703k19h19_90 : ChainAt false policyL703k19h19 19 19 71054 134436 1000000 :=
  ChainAt.cons partL703k19h19_90 (ChainAt.cons partL703k19h19_91 (ChainAt.cons partL703k19h19_92 (chainL703k19h19_93)))

private theorem chainL703k19h19_53 : ChainAt false policyL703k19h19 19 19 80223 92952 1000000 :=
  ChainAt.split (mid:=134436) (ChainAt.cons partL703k19h19_54 (ChainAt.cons partL703k19h19_55 (ChainAt.cons partL703k19h19_56 (ChainAt.cons partL703k19h19_57 (ChainAt.cons partL703k19h19_58 (chainL703k19h19_59)))))) (ChainAt.cons partL703k19h19_83 (ChainAt.cons partL703k19h19_84 (ChainAt.cons partL703k19h19_85 (ChainAt.cons partL703k19h19_86 (ChainAt.cons partL703k19h19_87 (ChainAt.cons partL703k19h19_88 (ChainAt.cons partL703k19h19_89 (chainL703k19h19_90))))))))

private theorem chainL703k19h19_47 : ChainAt false policyL703k19h19 19 19 84312 92952 1000000 :=
  ChainAt.cons partL703k19h19_47 (ChainAt.cons partL703k19h19_48 (ChainAt.cons partL703k19h19_49 (ChainAt.cons partL703k19h19_50 (ChainAt.cons partL703k19h19_51 (ChainAt.cons partL703k19h19_52 (chainL703k19h19_53))))))

private theorem chainL703k19h19_12 : ChainAt false policyL703k19h19 19 19 84312 0 1000000 :=
  ChainAt.split (mid:=92952) (chainL703k19h19_13) (chainL703k19h19_47)

private theorem coverL703k19h19 : Covers false policyL703k19h19 19 19 :=
  ChainAt.cons partL703k19h19_0 (ChainAt.cons partL703k19h19_1 (ChainAt.cons partL703k19h19_2 (ChainAt.cons partL703k19h19_3 (ChainAt.cons partL703k19h19_4 (ChainAt.cons partL703k19h19_5 (ChainAt.cons partL703k19h19_6 (ChainAt.cons partL703k19h19_7 (ChainAt.cons partL703k19h19_8 (ChainAt.cons partL703k19h19_9 (ChainAt.cons partL703k19h19_10 (ChainAt.cons partL703k19h19_11 (chainL703k19h19_12))))))))))))

theorem rangeL703k19h19 : Section 703 708 19 19 :=
  section_of (p:=9409) (u:=101927) (P:=46556) coverL703k19h19 tollL703k19h19 gainL703k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
