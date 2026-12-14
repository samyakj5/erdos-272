module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 575 to 603, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL575k14h14 : Mid.Policy := ⟨575, 603, 28, 14, 9174, 98094, false⟩

private theorem gainextraL575k14h14 : WorstPoint.Gram.checkGain true 13 30621 575 29 = true := by
  decide +kernel

private theorem tollextraL575k14h14 : WorstPoint.crestToll policyextraL575k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL575k14h14_0 : entry false policyextraL575k14h14 14 14 254000 155271 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_1 : entry false policyextraL575k14h14 14 14 155271 131216 3 1580179 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_2 : entry false policyextraL575k14h14 14 14 131216 117845 3 1452951 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_3 : entry false policyextraL575k14h14 14 14 117845 102076 3 1377145 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_4 : entry false policyextraL575k14h14 14 14 102076 90318 3 1281975 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_5 : entry false policyextraL575k14h14 14 14 90318 82576 3 1206121 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_6 : entry false policyextraL575k14h14 14 14 82576 76571 4 1153443 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_7 : entry false policyextraL575k14h14 14 14 76571 71330 4 1110861 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_8 : entry false policyextraL575k14h14 14 14 71330 66805 4 1072309 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_9 : entry false policyextraL575k14h14 14 14 66805 62996 4 1037869 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_10 : entry false policyextraL575k14h14 14 14 62996 59806 4 1007963 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_11 : entry false policyextraL575k14h14 14 14 59806 57111 4 982213 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_12 : entry false policyextraL575k14h14 14 14 57111 54773 4 959919 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_13 : entry false policyextraL575k14h14 14 14 54773 52735 4 940147 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_14 : entry false policyextraL575k14h14 14 14 52735 50948 4 922567 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_15 : entry false policyextraL575k14h14 14 14 50948 49379 4 906869 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_16 : entry false policyextraL575k14h14 14 14 49379 47962 4 892857 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_17 : entry false policyextraL575k14h14 14 14 47962 46815 4 880011 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_18 : entry false policyextraL575k14h14 14 14 46815 45773 4 869473 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_19 : entry false policyextraL575k14h14 14 14 45773 44906 4 859787 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_20 : entry false policyextraL575k14h14 14 14 44906 44171 4 851643 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_21 : entry false policyextraL575k14h14 14 14 44171 43481 4 844677 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_22 : entry false policyextraL575k14h14 14 14 43481 42764 4 838085 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_23 : entry false policyextraL575k14h14 14 14 42764 42154 4 831181 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_24 : entry false policyextraL575k14h14 14 14 42154 41654 4 825259 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_25 : entry false policyextraL575k14h14 14 14 41654 41212 4 820375 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_26 : entry false policyextraL575k14h14 14 14 41212 40868 4 816031 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_27 : entry false policyextraL575k14h14 14 14 40868 40499 4 812635 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_28 : entry false policyextraL575k14h14 14 14 40499 40179 4 808977 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_29 : entry false policyextraL575k14h14 14 14 40179 39933 4 805791 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_31 : entry false policyextraL575k14h14 14 14 39933 36767 4 803331 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_32 : entry false policyextraL575k14h14 14 14 36767 34313 4 770991 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_33 : entry false policyextraL575k14h14 14 14 34313 32389 4 744953 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_34 : entry false policyextraL575k14h14 14 14 32389 30962 4 723879 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_35 : entry false policyextraL575k14h14 14 14 30962 29757 4 707843 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_36 : entry false policyextraL575k14h14 14 14 29757 28859 4 694011 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_37 : entry false policyextraL575k14h14 14 14 28859 28189 4 683519 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_38 : entry false policyextraL575k14h14 14 14 28189 27736 4 675585 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_39 : entry false policyextraL575k14h14 14 14 27736 27246 4 670167 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_40 : entry false policyextraL575k14h14 14 14 27246 26810 4 664257 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_41 : entry false policyextraL575k14h14 14 14 26810 26495 4 658953 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_42 : entry false policyextraL575k14h14 14 14 26495 26205 4 655093 0 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_44 : entry false policyextraL575k14h14 14 14 26205 24520 4 651521 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_45 : entry false policyextraL575k14h14 14 14 24520 23245 4 630357 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_46 : entry false policyextraL575k14h14 14 14 23245 22335 4 613855 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_47 : entry false policyextraL575k14h14 14 14 22335 21561 4 601797 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_48 : entry false policyextraL575k14h14 14 14 21561 19946 4 1020495611842 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_49 : entry false policyextraL575k14h14 14 14 19946 16049 3 1073789642710 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_50 : entry false policyextraL575k14h14 14 14 16049 4541 3 510740 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_51 : entry false policyextraL575k14h14 14 14 4541 0 2 273548 0 20835 = true := by
  decide +kernel

private theorem partextraL575k14h14_52 : entry false policyextraL575k14h14 14 14 26205 23916 4 549989 20835 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_53 : entry false policyextraL575k14h14 14 14 23916 22016 3 512268 20835 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_54 : entry false policyextraL575k14h14 14 14 22016 16098 3 478468 20835 41670 = true := by
  decide +kernel

private theorem partextraL575k14h14_55 : entry false policyextraL575k14h14 14 14 16098 0 3 350014 20835 41670 = true := by
  decide +kernel

private theorem chainextraL575k14h14_43 : ChainAt false policyextraL575k14h14 14 14 26205 0 41670 :=
  ChainAt.split (mid:=20835) (ChainAt.cons partextraL575k14h14_44 (ChainAt.cons partextraL575k14h14_45 (ChainAt.cons partextraL575k14h14_46 (ChainAt.cons partextraL575k14h14_47 (ChainAt.cons partextraL575k14h14_48 (ChainAt.cons partextraL575k14h14_49 (ChainAt.cons partextraL575k14h14_50 (ChainAt.endAt partextraL575k14h14_51)))))))) (ChainAt.cons partextraL575k14h14_52 (ChainAt.cons partextraL575k14h14_53 (ChainAt.cons partextraL575k14h14_54 (ChainAt.endAt partextraL575k14h14_55))))

private theorem chainextraL575k14h14_41 : ChainAt false policyextraL575k14h14 14 14 26810 0 41670 :=
  ChainAt.cons partextraL575k14h14_41 (ChainAt.cons partextraL575k14h14_42 (chainextraL575k14h14_43))

private theorem partextraL575k14h14_56 : entry false policyextraL575k14h14 14 14 39933 35942 4 646371 41670 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_57 : entry false policyextraL575k14h14 14 14 35942 31884 4 585997 41670 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_58 : entry false policyextraL575k14h14 14 14 31884 27414 4 515979 41670 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_59 : entry false policyextraL575k14h14 14 14 27414 22455 4 422319 41670 1000000 = true := by
  decide +kernel

private theorem partextraL575k14h14_60 : entry false policyextraL575k14h14 14 14 22455 7493 3 894601163230 41670 1000000 = true := by
  decide +kernel

private theorem chainextraL575k14h14_61 : ChainAt false policyextraL575k14h14 14 14 7493 41670 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 7493) < 41670)

private theorem chainextraL575k14h14_30 : ChainAt false policyextraL575k14h14 14 14 39933 0 1000000 :=
  ChainAt.split (mid:=41670) (ChainAt.cons partextraL575k14h14_31 (ChainAt.cons partextraL575k14h14_32 (ChainAt.cons partextraL575k14h14_33 (ChainAt.cons partextraL575k14h14_34 (ChainAt.cons partextraL575k14h14_35 (ChainAt.cons partextraL575k14h14_36 (ChainAt.cons partextraL575k14h14_37 (ChainAt.cons partextraL575k14h14_38 (ChainAt.cons partextraL575k14h14_39 (ChainAt.cons partextraL575k14h14_40 (chainextraL575k14h14_41))))))))))) (ChainAt.cons partextraL575k14h14_56 (ChainAt.cons partextraL575k14h14_57 (ChainAt.cons partextraL575k14h14_58 (ChainAt.cons partextraL575k14h14_59 (ChainAt.cons partextraL575k14h14_60 (chainextraL575k14h14_61))))))

private theorem chainextraL575k14h14_27 : ChainAt false policyextraL575k14h14 14 14 40868 0 1000000 :=
  ChainAt.cons partextraL575k14h14_27 (ChainAt.cons partextraL575k14h14_28 (ChainAt.cons partextraL575k14h14_29 (chainextraL575k14h14_30)))

private theorem chainextraL575k14h14_13 : ChainAt false policyextraL575k14h14 14 14 54773 0 1000000 :=
  ChainAt.cons partextraL575k14h14_13 (ChainAt.cons partextraL575k14h14_14 (ChainAt.cons partextraL575k14h14_15 (ChainAt.cons partextraL575k14h14_16 (ChainAt.cons partextraL575k14h14_17 (ChainAt.cons partextraL575k14h14_18 (ChainAt.cons partextraL575k14h14_19 (ChainAt.cons partextraL575k14h14_20 (ChainAt.cons partextraL575k14h14_21 (ChainAt.cons partextraL575k14h14_22 (ChainAt.cons partextraL575k14h14_23 (ChainAt.cons partextraL575k14h14_24 (ChainAt.cons partextraL575k14h14_25 (ChainAt.cons partextraL575k14h14_26 (chainextraL575k14h14_27))))))))))))))

private theorem coverextraL575k14h14 : Covers false policyextraL575k14h14 14 14 :=
  ChainAt.cons partextraL575k14h14_0 (ChainAt.cons partextraL575k14h14_1 (ChainAt.cons partextraL575k14h14_2 (ChainAt.cons partextraL575k14h14_3 (ChainAt.cons partextraL575k14h14_4 (ChainAt.cons partextraL575k14h14_5 (ChainAt.cons partextraL575k14h14_6 (ChainAt.cons partextraL575k14h14_7 (ChainAt.cons partextraL575k14h14_8 (ChainAt.cons partextraL575k14h14_9 (ChainAt.cons partextraL575k14h14_10 (ChainAt.cons partextraL575k14h14_11 (ChainAt.cons partextraL575k14h14_12 (chainextraL575k14h14_13)))))))))))))

theorem rangeextraL575k14h14 : Section 575 603 14 14 :=
  section_of (k:=14) (H:=14) (N:=575) (M:=603) (p:=9174) (u:=98094) (P:=30621) coverextraL575k14h14 tollextraL575k14h14 gainextraL575k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
