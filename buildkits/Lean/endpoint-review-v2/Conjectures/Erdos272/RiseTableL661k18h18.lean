module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL661k18h18 : Mid.Policy := ⟨661, 689, 8, 5, 9655, 100999, false⟩

private theorem gainL661k18h18 : WorstPoint.Gram.checkGain true 17 42788 661 29 = true := by
  decide +kernel

private theorem tollL661k18h18 : WorstPoint.hitToll policyL661k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL661k18h18_0 : entry false policyL661k18h18 18 18 254000 151757 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_1 : entry false policyL661k18h18 18 18 151757 131449 4 1561443 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_2 : entry false policyL661k18h18 18 18 131449 121178 4 1453437 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_3 : entry false policyL661k18h18 18 18 121178 110223 4 1395627 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_4 : entry false policyL661k18h18 18 18 110223 101846 4 1331195 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_5 : entry false policyL661k18h18 18 18 101846 96387 4 1279735 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_6 : entry false policyL661k18h18 18 18 96387 93125 4 1245053 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_7 : entry false policyL661k18h18 18 18 93125 90917 4 1223857 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_8 : entry false policyL661k18h18 18 18 90917 89416 5 1209299 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_9 : entry false policyL661k18h18 18 18 89416 88337 5 1199303 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_10 : entry false policyL661k18h18 18 18 88337 87600 5 1192063 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_11 : entry false policyL661k18h18 18 18 87600 87090 5 1187093 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_12 : entry false policyL661k18h18 18 18 87090 86687 5 1183643 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_13 : entry false policyL661k18h18 18 18 86687 86380 5 1180909 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_14 : entry false policyL661k18h18 18 18 86380 85997 5 1178821 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_15 : entry false policyL661k18h18 18 18 85997 85721 5 1176211 0 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_17 : entry false policyL661k18h18 18 18 85721 80083 5 1174327 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_18 : entry false policyL661k18h18 18 18 80083 76393 5 1135159 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_19 : entry false policyL661k18h18 18 18 76393 74140 5 1108773 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_20 : entry false policyL661k18h18 18 18 74140 72727 5 1092349 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_21 : entry false policyL661k18h18 18 18 72727 71659 5 1081919 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_22 : entry false policyL661k18h18 18 18 71659 71023 5 1073969 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_23 : entry false policyL661k18h18 18 18 71023 70645 5 1069207 0 94687 = true := by
  decide +kernel

private theorem partL661k18h18_25 : entry false policyL661k18h18 18 18 70645 67619 5 1066367 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_26 : entry false policyL661k18h18 18 18 67619 65705 5 1043349 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_27 : entry false policyL661k18h18 18 18 65705 64301 5 1028521 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_28 : entry false policyL661k18h18 18 18 64301 63419 5 1017507 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_29 : entry false policyL661k18h18 18 18 63419 62878 5 1010527 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_30 : entry false policyL661k18h18 18 18 62878 62552 5 1006221 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_31 : entry false policyL661k18h18 18 18 62552 62313 5 1003617 0 47343 = true := by
  decide +kernel

private theorem partL661k18h18_33 : entry false policyL661k18h18 18 18 62313 60583 5 1001705 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_34 : entry false policyL661k18h18 18 18 60583 59038 4 987746 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_35 : entry false policyL661k18h18 18 18 59038 56336 4 975110 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_36 : entry false policyL661k18h18 18 18 56336 51674 4 952610 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_37 : entry false policyL661k18h18 18 18 51674 43461 4 912478 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_38 : entry false policyL661k18h18 18 18 43461 28782 4 837094 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_39 : entry false policyL661k18h18 18 18 28782 1527 4 681812 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_40 : entry false policyL661k18h18 18 18 1527 0 2 159508 0 23671 = true := by
  decide +kernel

private theorem partL661k18h18_41 : entry false policyL661k18h18 18 18 62313 60605 5 950479 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_42 : entry false policyL661k18h18 18 18 60605 59475 5 935165 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_43 : entry false policyL661k18h18 18 18 59475 57602 4 924884 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_44 : entry false policyL661k18h18 18 18 57602 54383 4 907576 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_45 : entry false policyL661k18h18 18 18 54383 48765 4 876982 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_46 : entry false policyL661k18h18 18 18 48765 38925 4 820682 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_47 : entry false policyL661k18h18 18 18 38925 21322 4 710598 23671 47343 = true := by
  decide +kernel

private theorem partL661k18h18_48 : entry false policyL661k18h18 18 18 21322 0 3 443004 23671 47343 = true := by
  decide +kernel

private theorem chainL661k18h18_32 : ChainAt false policyL661k18h18 18 18 62313 0 47343 :=
  ChainAt.split (mid:=23671) (ChainAt.cons partL661k18h18_33 (ChainAt.cons partL661k18h18_34 (ChainAt.cons partL661k18h18_35 (ChainAt.cons partL661k18h18_36 (ChainAt.cons partL661k18h18_37 (ChainAt.cons partL661k18h18_38 (ChainAt.cons partL661k18h18_39 (ChainAt.endAt partL661k18h18_40)))))))) (ChainAt.cons partL661k18h18_41 (ChainAt.cons partL661k18h18_42 (ChainAt.cons partL661k18h18_43 (ChainAt.cons partL661k18h18_44 (ChainAt.cons partL661k18h18_45 (ChainAt.cons partL661k18h18_46 (ChainAt.cons partL661k18h18_47 (ChainAt.endAt partL661k18h18_48))))))))

private theorem chainL661k18h18_27 : ChainAt false policyL661k18h18 18 18 65705 0 47343 :=
  ChainAt.cons partL661k18h18_27 (ChainAt.cons partL661k18h18_28 (ChainAt.cons partL661k18h18_29 (ChainAt.cons partL661k18h18_30 (ChainAt.cons partL661k18h18_31 (chainL661k18h18_32)))))

private theorem partL661k18h18_49 : entry false policyL661k18h18 18 18 70645 67578 5 969979 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_50 : entry false policyL661k18h18 18 18 67578 65510 5 941375 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_51 : entry false policyL661k18h18 18 18 65510 63959 5 921527 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_52 : entry false policyL661k18h18 18 18 63959 62884 5 906321 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_53 : entry false policyL661k18h18 18 18 62884 62177 5 895613 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_54 : entry false policyL661k18h18 18 18 62177 61700 5 888491 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_55 : entry false policyL661k18h18 18 18 61700 61373 5 883649 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_56 : entry false policyL661k18h18 18 18 61373 61058 5 880313 47343 94687 = true := by
  decide +kernel

private theorem partL661k18h18_58 : entry false policyL661k18h18 18 18 61058 59361 5 877085 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_59 : entry false policyL661k18h18 18 18 59361 57597 4 859462 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_60 : entry false policyL661k18h18 18 18 57597 54574 4 840702 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_61 : entry false policyL661k18h18 18 18 54574 49320 4 807398 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_62 : entry false policyL661k18h18 18 18 49320 40064 4 745452 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_63 : entry false policyL661k18h18 18 18 40064 23348 4 618700 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_64 : entry false policyL661k18h18 18 18 23348 0 3 159446 47343 71015 = true := by
  decide +kernel

private theorem partL661k18h18_65 : entry false policyL661k18h18 18 18 61058 58268 5 800199 71015 94687 = true := by
  decide +kernel

private theorem partL661k18h18_66 : entry false policyL661k18h18 18 18 58268 55458 4 765184 71015 94687 = true := by
  decide +kernel

private theorem partL661k18h18_67 : entry false policyL661k18h18 18 18 55458 50563 4 727794 71015 94687 = true := by
  decide +kernel

private theorem partL661k18h18_68 : entry false policyL661k18h18 18 18 50563 41808 4 656172 71015 94687 = true := by
  decide +kernel

private theorem partL661k18h18_69 : entry false policyL661k18h18 18 18 41808 24732 4 493054 71015 94687 = true := by
  decide +kernel

private theorem chainL661k18h18_70 : ChainAt false policyL661k18h18 18 18 24732 71015 94687 :=
  ChainAt.close (by decide +kernel : min 94687 (Maple.exteriorCost 24732) < 71015)

private theorem chainL661k18h18_57 : ChainAt false policyL661k18h18 18 18 61058 47343 94687 :=
  ChainAt.split (mid:=71015) (ChainAt.cons partL661k18h18_58 (ChainAt.cons partL661k18h18_59 (ChainAt.cons partL661k18h18_60 (ChainAt.cons partL661k18h18_61 (ChainAt.cons partL661k18h18_62 (ChainAt.cons partL661k18h18_63 (ChainAt.endAt partL661k18h18_64))))))) (ChainAt.cons partL661k18h18_65 (ChainAt.cons partL661k18h18_66 (ChainAt.cons partL661k18h18_67 (ChainAt.cons partL661k18h18_68 (ChainAt.cons partL661k18h18_69 (chainL661k18h18_70))))))

private theorem chainL661k18h18_51 : ChainAt false policyL661k18h18 18 18 65510 47343 94687 :=
  ChainAt.cons partL661k18h18_51 (ChainAt.cons partL661k18h18_52 (ChainAt.cons partL661k18h18_53 (ChainAt.cons partL661k18h18_54 (ChainAt.cons partL661k18h18_55 (ChainAt.cons partL661k18h18_56 (chainL661k18h18_57))))))

private theorem chainL661k18h18_24 : ChainAt false policyL661k18h18 18 18 70645 0 94687 :=
  ChainAt.split (mid:=47343) (ChainAt.cons partL661k18h18_25 (ChainAt.cons partL661k18h18_26 (chainL661k18h18_27))) (ChainAt.cons partL661k18h18_49 (ChainAt.cons partL661k18h18_50 (chainL661k18h18_51)))

private theorem partL661k18h18_71 : entry false policyL661k18h18 18 18 85721 80079 5 998741 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_72 : entry false policyL661k18h18 18 18 80079 74975 5 940661 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_73 : entry false policyL661k18h18 18 18 74975 70511 5 883927 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_74 : entry false policyL661k18h18 18 18 70511 66221 5 830183 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_75 : entry false policyL661k18h18 18 18 66221 62053 5 773869 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_76 : entry false policyL661k18h18 18 18 62053 57915 5 713359 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_77 : entry false policyL661k18h18 18 18 57915 53380 5 645353 94687 1000000 = true := by
  decide +kernel

private theorem partL661k18h18_78 : entry false policyL661k18h18 18 18 53380 44695 5 556508 94687 1000000 = true := by
  decide +kernel

private theorem chainL661k18h18_79 : ChainAt false policyL661k18h18 18 18 44695 94687 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44695) < 94687)

private theorem chainL661k18h18_16 : ChainAt false policyL661k18h18 18 18 85721 0 1000000 :=
  ChainAt.split (mid:=94687) (ChainAt.cons partL661k18h18_17 (ChainAt.cons partL661k18h18_18 (ChainAt.cons partL661k18h18_19 (ChainAt.cons partL661k18h18_20 (ChainAt.cons partL661k18h18_21 (ChainAt.cons partL661k18h18_22 (ChainAt.cons partL661k18h18_23 (chainL661k18h18_24)))))))) (ChainAt.cons partL661k18h18_71 (ChainAt.cons partL661k18h18_72 (ChainAt.cons partL661k18h18_73 (ChainAt.cons partL661k18h18_74 (ChainAt.cons partL661k18h18_75 (ChainAt.cons partL661k18h18_76 (ChainAt.cons partL661k18h18_77 (ChainAt.cons partL661k18h18_78 (chainL661k18h18_79)))))))))

private theorem chainL661k18h18_13 : ChainAt false policyL661k18h18 18 18 86687 0 1000000 :=
  ChainAt.cons partL661k18h18_13 (ChainAt.cons partL661k18h18_14 (ChainAt.cons partL661k18h18_15 (chainL661k18h18_16)))

private theorem coverL661k18h18 : Covers false policyL661k18h18 18 18 :=
  ChainAt.cons partL661k18h18_0 (ChainAt.cons partL661k18h18_1 (ChainAt.cons partL661k18h18_2 (ChainAt.cons partL661k18h18_3 (ChainAt.cons partL661k18h18_4 (ChainAt.cons partL661k18h18_5 (ChainAt.cons partL661k18h18_6 (ChainAt.cons partL661k18h18_7 (ChainAt.cons partL661k18h18_8 (ChainAt.cons partL661k18h18_9 (ChainAt.cons partL661k18h18_10 (ChainAt.cons partL661k18h18_11 (ChainAt.cons partL661k18h18_12 (chainL661k18h18_13)))))))))))))

theorem rangeL661k18h18 : Section 661 689 18 18 :=
  section_of (p:=9655) (u:=100999) (P:=42788) coverL661k18h18 tollL661k18h18 gainL661k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
