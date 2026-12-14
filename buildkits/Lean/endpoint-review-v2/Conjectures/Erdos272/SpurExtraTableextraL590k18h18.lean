module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL590k18h18 : Mid.Policy := ⟨590, 603, 29, 18, 10273, 102928, false⟩

private theorem gainextraL590k18h18 : WorstPoint.Gram.checkGain true 17 42282 590 14 = true := by
  decide +kernel

private theorem tollextraL590k18h18 : WorstPoint.crestToll policyextraL590k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL590k18h18_0 : entry false policyextraL590k18h18 18 18 254000 166346 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_1 : entry false policyextraL590k18h18 18 18 166346 149771 4 1635423 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_2 : entry false policyextraL590k18h18 18 18 149771 141649 4 1552013 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_3 : entry false policyextraL590k18h18 18 18 141649 137550 4 1509453 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_4 : entry false policyextraL590k18h18 18 18 137550 135547 4 1487511 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_5 : entry false policyextraL590k18h18 18 18 135547 134497 4 1476671 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_6 : entry false policyextraL590k18h18 18 18 134497 134033 4 1470955 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_8 : entry false policyextraL590k18h18 18 18 134033 123468 4 1468423 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_9 : entry false policyextraL590k18h18 18 18 123468 114505 5 1409523 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_10 : entry false policyextraL590k18h18 18 18 114505 106795 5 1357545 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_11 : entry false policyextraL590k18h18 18 18 106795 101948 5 1311183 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_12 : entry false policyextraL590k18h18 18 18 101948 98793 5 1281173 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_13 : entry false policyextraL590k18h18 18 18 98793 96970 5 1261257 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_14 : entry false policyextraL590k18h18 18 18 96970 95827 5 1249603 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_15 : entry false policyextraL590k18h18 18 18 95827 95236 5 1242239 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_16 : entry false policyextraL590k18h18 18 18 95236 94896 5 1238415 0 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_18 : entry false policyextraL590k18h18 18 18 94896 90170 5 1236209 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_19 : entry false policyextraL590k18h18 18 18 90170 87265 5 1205135 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_20 : entry false policyextraL590k18h18 18 18 87265 85572 5 1185627 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_21 : entry false policyextraL590k18h18 18 18 85572 84664 5 1174109 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_22 : entry false policyextraL590k18h18 18 18 84664 84184 5 1167885 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_23 : entry false policyextraL590k18h18 18 18 84184 83826 5 1164581 0 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_25 : entry false policyextraL590k18h18 18 18 83826 77786 4 723355885464 0 39865 = true := by
  decide +kernel

private theorem partextraL590k18h18_26 : entry false policyextraL590k18h18 18 18 77786 69689 4 748381867986 0 39865 = true := by
  decide +kernel

private theorem partextraL590k18h18_27 : entry false policyextraL590k18h18 18 18 69689 58813 4 782451842398 0 39865 = true := by
  decide +kernel

private theorem partextraL590k18h18_28 : entry false policyextraL590k18h18 18 18 58813 44218 4 829209803264 0 39865 = true := by
  decide +kernel

private theorem partextraL590k18h18_29 : entry false policyextraL590k18h18 18 18 44218 24696 4 893891739014 0 39865 = true := by
  decide +kernel

private theorem partextraL590k18h18_30 : entry false policyextraL590k18h18 18 18 24696 0 3 632600 0 39865 = true := by
  decide +kernel

private theorem chainextraL590k18h18_27 : ChainAt false policyextraL590k18h18 18 18 69689 0 39865 :=
  ChainAt.cons partextraL590k18h18_27 (ChainAt.cons partextraL590k18h18_28 (ChainAt.cons partextraL590k18h18_29 (ChainAt.endAt partextraL590k18h18_30)))

private theorem partextraL590k18h18_31 : entry false policyextraL590k18h18 18 18 83826 81929 5 1097957 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_32 : entry false policyextraL590k18h18 18 18 81929 80003 4 580525663406 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_33 : entry false policyextraL590k18h18 18 18 80003 77485 4 588323655662 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_34 : entry false policyextraL590k18h18 18 18 77485 74235 4 598563645204 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_35 : entry false policyextraL590k18h18 18 18 74235 70010 4 611861631110 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_36 : entry false policyextraL590k18h18 18 18 70010 64588 4 629287611680 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_37 : entry false policyextraL590k18h18 18 18 64588 57504 4 651881584636 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_38 : entry false policyextraL590k18h18 18 18 57504 48283 4 681811544964 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_39 : entry false policyextraL590k18h18 18 18 48283 34350 4 761938 39865 79730 = true := by
  decide +kernel

private theorem partextraL590k18h18_40 : entry false policyextraL590k18h18 18 18 34350 10407 4 570596 39865 79730 = true := by
  decide +kernel

private theorem chainextraL590k18h18_41 : ChainAt false policyextraL590k18h18 18 18 10407 39865 79730 :=
  ChainAt.close (by decide +kernel : min 79730 (Maple.exteriorCost 10407) < 39865)

private theorem chainextraL590k18h18_33 : ChainAt false policyextraL590k18h18 18 18 80003 39865 79730 :=
  ChainAt.cons partextraL590k18h18_33 (ChainAt.cons partextraL590k18h18_34 (ChainAt.cons partextraL590k18h18_35 (ChainAt.cons partextraL590k18h18_36 (ChainAt.cons partextraL590k18h18_37 (ChainAt.cons partextraL590k18h18_38 (ChainAt.cons partextraL590k18h18_39 (ChainAt.cons partextraL590k18h18_40 (chainextraL590k18h18_41))))))))

private theorem chainextraL590k18h18_24 : ChainAt false policyextraL590k18h18 18 18 83826 0 79730 :=
  ChainAt.split (mid:=39865) (ChainAt.cons partextraL590k18h18_25 (ChainAt.cons partextraL590k18h18_26 (chainextraL590k18h18_27))) (ChainAt.cons partextraL590k18h18_31 (ChainAt.cons partextraL590k18h18_32 (chainextraL590k18h18_33)))

private theorem partextraL590k18h18_42 : entry false policyextraL590k18h18 18 18 94896 91517 5 1115263 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_43 : entry false policyextraL590k18h18 18 18 91517 89155 5 1086425 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_44 : entry false policyextraL590k18h18 18 18 89155 87764 5 1065719 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_45 : entry false policyextraL590k18h18 18 18 87764 86831 5 1053299 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_46 : entry false policyextraL590k18h18 18 18 86831 86234 5 1044871 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_47 : entry false policyextraL590k18h18 18 18 86234 85853 5 1039437 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_48 : entry false policyextraL590k18h18 18 18 85853 85627 5 1035951 79730 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_50 : entry false policyextraL590k18h18 18 18 85627 83228 5 1033875 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_51 : entry false policyextraL590k18h18 18 18 83228 81670 5 1011539 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_52 : entry false policyextraL590k18h18 18 18 81670 80703 5 996713 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_53 : entry false policyextraL590k18h18 18 18 80703 80046 5 987377 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_54 : entry false policyextraL590k18h18 18 18 80046 79615 5 980973 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_55 : entry false policyextraL590k18h18 18 18 79615 79383 5 976743 79730 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_57 : entry false policyextraL590k18h18 18 18 79383 76250 5 402235376692 79730 99662 = true := by
  decide +kernel

private theorem partextraL590k18h18_58 : entry false policyextraL590k18h18 18 18 76250 72083 5 414487357426 79730 99662 = true := by
  decide +kernel

private theorem partextraL590k18h18_59 : entry false policyextraL590k18h18 18 18 72083 66592 5 430897329826 79730 99662 = true := by
  decide +kernel

private theorem partextraL590k18h18_60 : entry false policyextraL590k18h18 18 18 66592 59240 5 452727289284 79730 99662 = true := by
  decide +kernel

private theorem partextraL590k18h18_61 : entry false policyextraL590k18h18 18 18 59240 49156 5 482335224956 79730 99662 = true := by
  decide +kernel

private theorem partextraL590k18h18_62 : entry false policyextraL590k18h18 18 18 49156 34247 5 580694 79730 99662 = true := by
  decide +kernel

private theorem chainextraL590k18h18_63 : ChainAt false policyextraL590k18h18 18 18 34247 79730 99662 :=
  ChainAt.close (by decide +kernel : min 99662 (Maple.exteriorCost 34247) < 79730)

private theorem partextraL590k18h18_64 : entry false policyextraL590k18h18 18 18 79383 77451 5 919261 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_65 : entry false policyextraL590k18h18 18 18 77451 75269 5 336999234334 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_66 : entry false policyextraL590k18h18 18 18 75269 72353 5 345475217184 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_67 : entry false policyextraL590k18h18 18 18 72353 68443 5 356855192700 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_68 : entry false policyextraL590k18h18 18 18 68443 63098 5 372217156508 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_69 : entry false policyextraL590k18h18 18 18 63098 55695 5 393405098728 99662 119595 = true := by
  decide +kernel

private theorem partextraL590k18h18_70 : entry false policyextraL590k18h18 18 18 55695 44223 5 568776 99662 119595 = true := by
  decide +kernel

private theorem chainextraL590k18h18_71 : ChainAt false policyextraL590k18h18 18 18 44223 99662 119595 :=
  ChainAt.close (by decide +kernel : min 119595 (Maple.exteriorCost 44223) < 99662)

private theorem chainextraL590k18h18_56 : ChainAt false policyextraL590k18h18 18 18 79383 79730 119595 :=
  ChainAt.split (mid:=99662) (ChainAt.cons partextraL590k18h18_57 (ChainAt.cons partextraL590k18h18_58 (ChainAt.cons partextraL590k18h18_59 (ChainAt.cons partextraL590k18h18_60 (ChainAt.cons partextraL590k18h18_61 (ChainAt.cons partextraL590k18h18_62 (chainextraL590k18h18_63))))))) (ChainAt.cons partextraL590k18h18_64 (ChainAt.cons partextraL590k18h18_65 (ChainAt.cons partextraL590k18h18_66 (ChainAt.cons partextraL590k18h18_67 (ChainAt.cons partextraL590k18h18_68 (ChainAt.cons partextraL590k18h18_69 (ChainAt.cons partextraL590k18h18_70 (chainextraL590k18h18_71))))))))

private theorem chainextraL590k18h18_51 : ChainAt false policyextraL590k18h18 18 18 83228 79730 119595 :=
  ChainAt.cons partextraL590k18h18_51 (ChainAt.cons partextraL590k18h18_52 (ChainAt.cons partextraL590k18h18_53 (ChainAt.cons partextraL590k18h18_54 (ChainAt.cons partextraL590k18h18_55 (chainextraL590k18h18_56)))))

private theorem partextraL590k18h18_72 : entry false policyextraL590k18h18 18 18 85627 82473 5 929111 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_73 : entry false policyextraL590k18h18 18 18 82473 80191 5 891281 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_74 : entry false policyextraL590k18h18 18 18 80191 78493 5 862473 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_75 : entry false policyextraL590k18h18 18 18 78493 77221 5 840135 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_76 : entry false policyextraL590k18h18 18 18 77221 76222 5 822837 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_77 : entry false policyextraL590k18h18 18 18 76222 75481 5 808881 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_78 : entry false policyextraL590k18h18 18 18 75481 74933 5 798303 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_79 : entry false policyextraL590k18h18 18 18 74933 74425 5 790349 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_80 : entry false policyextraL590k18h18 18 18 74425 73958 5 782869 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_81 : entry false policyextraL590k18h18 18 18 73958 73578 5 775901 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_82 : entry false policyextraL590k18h18 18 18 73578 73278 5 770165 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_83 : entry false policyextraL590k18h18 18 18 73278 73038 5 765591 119595 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_85 : entry false policyextraL590k18h18 18 18 73038 70154 5 281841043740 119595 139129 = true := by
  decide +kernel

private theorem partextraL590k18h18_86 : entry false policyextraL590k18h18 18 18 70154 66085 5 293041008370 119595 139129 = true := by
  decide +kernel

private theorem partextraL590k18h18_87 : entry false policyextraL590k18h18 18 18 66085 60020 5 308944949390 119595 139129 = true := by
  decide +kernel

private theorem partextraL590k18h18_88 : entry false policyextraL590k18h18 18 18 60020 47205 5 332882822592 119595 139129 = true := by
  decide +kernel

private theorem chainextraL590k18h18_89 : ChainAt false policyextraL590k18h18 18 18 47205 119595 139129 :=
  ChainAt.close (by decide +kernel : min 139129 (Maple.exteriorCost 47205) < 119595)

private theorem chainextraL590k18h18_87 : ChainAt false policyextraL590k18h18 18 18 66085 119595 139129 :=
  ChainAt.cons partextraL590k18h18_87 (ChainAt.cons partextraL590k18h18_88 (chainextraL590k18h18_89))

private theorem partextraL590k18h18_90 : entry false policyextraL590k18h18 18 18 73038 69005 5 646957 139129 159461 = true := by
  decide +kernel

private theorem partextraL590k18h18_91 : entry false policyextraL590k18h18 18 18 69005 60808 5 227076771014 139129 159461 = true := by
  decide +kernel

private theorem chainextraL590k18h18_92 : ChainAt false policyextraL590k18h18 18 18 60808 139129 159461 :=
  ChainAt.close (by decide +kernel : min 159461 (Maple.exteriorCost 60808) < 139129)

private theorem chainextraL590k18h18_84 : ChainAt false policyextraL590k18h18 18 18 73038 119595 159461 :=
  ChainAt.split (mid:=139129) (ChainAt.cons partextraL590k18h18_85 (ChainAt.cons partextraL590k18h18_86 (chainextraL590k18h18_87))) (ChainAt.cons partextraL590k18h18_90 (ChainAt.cons partextraL590k18h18_91 (chainextraL590k18h18_92)))

private theorem chainextraL590k18h18_73 : ChainAt false policyextraL590k18h18 18 18 82473 119595 159461 :=
  ChainAt.cons partextraL590k18h18_73 (ChainAt.cons partextraL590k18h18_74 (ChainAt.cons partextraL590k18h18_75 (ChainAt.cons partextraL590k18h18_76 (ChainAt.cons partextraL590k18h18_77 (ChainAt.cons partextraL590k18h18_78 (ChainAt.cons partextraL590k18h18_79 (ChainAt.cons partextraL590k18h18_80 (ChainAt.cons partextraL590k18h18_81 (ChainAt.cons partextraL590k18h18_82 (ChainAt.cons partextraL590k18h18_83 (chainextraL590k18h18_84)))))))))))

private theorem chainextraL590k18h18_49 : ChainAt false policyextraL590k18h18 18 18 85627 79730 159461 :=
  ChainAt.split (mid:=119595) (ChainAt.cons partextraL590k18h18_50 (chainextraL590k18h18_51)) (ChainAt.cons partextraL590k18h18_72 (chainextraL590k18h18_73))

private theorem chainextraL590k18h18_17 : ChainAt false policyextraL590k18h18 18 18 94896 0 159461 :=
  ChainAt.split (mid:=79730) (ChainAt.cons partextraL590k18h18_18 (ChainAt.cons partextraL590k18h18_19 (ChainAt.cons partextraL590k18h18_20 (ChainAt.cons partextraL590k18h18_21 (ChainAt.cons partextraL590k18h18_22 (ChainAt.cons partextraL590k18h18_23 (chainextraL590k18h18_24))))))) (ChainAt.cons partextraL590k18h18_42 (ChainAt.cons partextraL590k18h18_43 (ChainAt.cons partextraL590k18h18_44 (ChainAt.cons partextraL590k18h18_45 (ChainAt.cons partextraL590k18h18_46 (ChainAt.cons partextraL590k18h18_47 (ChainAt.cons partextraL590k18h18_48 (chainextraL590k18h18_49))))))))

private theorem chainextraL590k18h18_13 : ChainAt false policyextraL590k18h18 18 18 98793 0 159461 :=
  ChainAt.cons partextraL590k18h18_13 (ChainAt.cons partextraL590k18h18_14 (ChainAt.cons partextraL590k18h18_15 (ChainAt.cons partextraL590k18h18_16 (chainextraL590k18h18_17))))

private theorem partextraL590k18h18_93 : entry false policyextraL590k18h18 18 18 134033 121847 5 1308089 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_94 : entry false policyextraL590k18h18 18 18 121847 111655 5 1203591 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_95 : entry false policyextraL590k18h18 18 18 111655 103049 5 1105549 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_96 : entry false policyextraL590k18h18 18 18 103049 95470 5 1011987 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_97 : entry false policyextraL590k18h18 18 18 95470 88603 5 917519 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_98 : entry false policyextraL590k18h18 18 18 88603 81875 5 816555 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_99 : entry false policyextraL590k18h18 18 18 81875 74424 5 691737 159461 1000000 = true := by
  decide +kernel

private theorem partextraL590k18h18_100 : entry false policyextraL590k18h18 18 18 74424 62958 6 452567 159461 1000000 = true := by
  decide +kernel

private theorem chainextraL590k18h18_101 : ChainAt false policyextraL590k18h18 18 18 62958 159461 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62958) < 159461)

private theorem chainextraL590k18h18_98 : ChainAt false policyextraL590k18h18 18 18 88603 159461 1000000 :=
  ChainAt.cons partextraL590k18h18_98 (ChainAt.cons partextraL590k18h18_99 (ChainAt.cons partextraL590k18h18_100 (chainextraL590k18h18_101)))

private theorem chainextraL590k18h18_7 : ChainAt false policyextraL590k18h18 18 18 134033 0 1000000 :=
  ChainAt.split (mid:=159461) (ChainAt.cons partextraL590k18h18_8 (ChainAt.cons partextraL590k18h18_9 (ChainAt.cons partextraL590k18h18_10 (ChainAt.cons partextraL590k18h18_11 (ChainAt.cons partextraL590k18h18_12 (chainextraL590k18h18_13)))))) (ChainAt.cons partextraL590k18h18_93 (ChainAt.cons partextraL590k18h18_94 (ChainAt.cons partextraL590k18h18_95 (ChainAt.cons partextraL590k18h18_96 (ChainAt.cons partextraL590k18h18_97 (chainextraL590k18h18_98))))))

private theorem coverextraL590k18h18 : Covers false policyextraL590k18h18 18 18 :=
  ChainAt.cons partextraL590k18h18_0 (ChainAt.cons partextraL590k18h18_1 (ChainAt.cons partextraL590k18h18_2 (ChainAt.cons partextraL590k18h18_3 (ChainAt.cons partextraL590k18h18_4 (ChainAt.cons partextraL590k18h18_5 (ChainAt.cons partextraL590k18h18_6 (chainextraL590k18h18_7)))))))

theorem rangeextraL590k18h18 : Section 590 603 18 18 :=
  section_of (k:=18) (H:=18) (N:=590) (M:=603) (p:=10273) (u:=102928) (P:=42282) coverextraL590k18h18 tollextraL590k18h18 gainextraL590k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
