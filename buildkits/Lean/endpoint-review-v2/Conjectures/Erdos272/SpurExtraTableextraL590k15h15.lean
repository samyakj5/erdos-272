module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL590k15h15 : Mid.Policy := ⟨590, 603, 29, 15, 9355, 99403, false⟩

private theorem gainextraL590k15h15 : WorstPoint.Gram.checkGain true 14 33780 590 14 = true := by
  decide +kernel

private theorem tollextraL590k15h15 : WorstPoint.crestToll policyextraL590k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL590k15h15_0 : entry false policyextraL590k15h15 15 15 254000 153044 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_1 : entry false policyextraL590k15h15 15 15 153044 129341 3 1568835 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_2 : entry false policyextraL590k15h15 15 15 129341 117610 3 1442563 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_3 : entry false policyextraL590k15h15 15 15 117610 102893 4 1375775 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_4 : entry false policyextraL590k15h15 15 15 102893 90447 4 1287079 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_5 : entry false policyextraL590k15h15 15 15 90447 80635 4 1206979 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_6 : entry false policyextraL590k15h15 15 15 80635 73144 4 1139855 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_7 : entry false policyextraL590k15h15 15 15 73144 67504 4 1085807 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_8 : entry false policyextraL590k15h15 15 15 67504 63330 4 1043263 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_9 : entry false policyextraL590k15h15 15 15 63330 60254 4 1010621 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_10 : entry false policyextraL590k15h15 15 15 60254 57813 4 985869 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_11 : entry false policyextraL590k15h15 15 15 57813 56029 4 965775 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_12 : entry false policyextraL590k15h15 15 15 56029 54582 4 950819 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_13 : entry false policyextraL590k15h15 15 15 54582 53556 4 938513 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_14 : entry false policyextraL590k15h15 15 15 53556 52762 4 929689 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_15 : entry false policyextraL590k15h15 15 15 52762 52191 4 922801 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_16 : entry false policyextraL590k15h15 15 15 52191 51771 4 917815 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_17 : entry false policyextraL590k15h15 15 15 51771 51480 4 914131 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_18 : entry false policyextraL590k15h15 15 15 51480 51178 4 911571 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_19 : entry false policyextraL590k15h15 15 15 51178 50850 4 908905 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_20 : entry false policyextraL590k15h15 15 15 50850 50620 4 905999 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_22 : entry false policyextraL590k15h15 15 15 50620 47066 4 903957 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_23 : entry false policyextraL590k15h15 15 15 47066 44829 4 871789 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_24 : entry false policyextraL590k15h15 15 15 44829 43456 4 850917 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_25 : entry false policyextraL590k15h15 15 15 43456 42508 4 837847 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_26 : entry false policyextraL590k15h15 15 15 42508 41869 4 828701 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_27 : entry false policyextraL590k15h15 15 15 41869 41483 4 822479 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_28 : entry false policyextraL590k15h15 15 15 41483 41253 4 818697 0 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_30 : entry false policyextraL590k15h15 15 15 41253 39375 4 816435 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_31 : entry false policyextraL590k15h15 15 15 39375 38091 4 797727 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_32 : entry false policyextraL590k15h15 15 15 38091 37210 5 784679 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_33 : entry false policyextraL590k15h15 15 15 37210 36487 5 775597 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_34 : entry false policyextraL590k15h15 15 15 36487 35839 5 768065 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_35 : entry false policyextraL590k15h15 15 15 35839 35306 5 761249 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_36 : entry false policyextraL590k15h15 15 15 35306 34764 5 755597 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_37 : entry false policyextraL590k15h15 15 15 34764 34255 5 749807 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_38 : entry false policyextraL590k15h15 15 15 34255 33744 4 956529700854 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_39 : entry false policyextraL590k15h15 15 15 33744 32767 4 958921697702 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_40 : entry false policyextraL590k15h15 15 15 32767 30886 4 963505691572 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_41 : entry false policyextraL590k15h15 15 15 30886 27176 4 972363679340 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_42 : entry false policyextraL590k15h15 15 15 27176 19927 4 989971653376 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_43 : entry false policyextraL590k15h15 15 15 19927 3504 4 568654 0 26740 = true := by
  decide +kernel

private theorem partextraL590k15h15_44 : entry false policyextraL590k15h15 15 15 3504 0 2 240780 0 26740 = true := by
  decide +kernel

private theorem chainextraL590k15h15_41 : ChainAt false policyextraL590k15h15 15 15 30886 0 26740 :=
  ChainAt.cons partextraL590k15h15_41 (ChainAt.cons partextraL590k15h15_42 (ChainAt.cons partextraL590k15h15_43 (ChainAt.endAt partextraL590k15h15_44)))

private theorem partextraL590k15h15_45 : entry false policyextraL590k15h15 15 15 41253 39310 4 727547 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_46 : entry false policyextraL590k15h15 15 15 39310 37622 5 703933 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_47 : entry false policyextraL590k15h15 15 15 37622 35919 5 682695 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_48 : entry false policyextraL590k15h15 15 15 35919 34369 5 660511 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_49 : entry false policyextraL590k15h15 15 15 34369 32804 5 639585 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_50 : entry false policyextraL590k15h15 15 15 32804 29880 4 857947475610 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_51 : entry false policyextraL590k15h15 15 15 29880 23190 4 574220 26740 53480 = true := by
  decide +kernel

private theorem partextraL590k15h15_52 : entry false policyextraL590k15h15 15 15 23190 6118 4 457456 26740 53480 = true := by
  decide +kernel

private theorem chainextraL590k15h15_53 : ChainAt false policyextraL590k15h15 15 15 6118 26740 53480 :=
  ChainAt.close (by decide +kernel : min 53480 (Maple.exteriorCost 6118) < 26740)

private theorem chainextraL590k15h15_29 : ChainAt false policyextraL590k15h15 15 15 41253 0 53480 :=
  ChainAt.split (mid:=26740) (ChainAt.cons partextraL590k15h15_30 (ChainAt.cons partextraL590k15h15_31 (ChainAt.cons partextraL590k15h15_32 (ChainAt.cons partextraL590k15h15_33 (ChainAt.cons partextraL590k15h15_34 (ChainAt.cons partextraL590k15h15_35 (ChainAt.cons partextraL590k15h15_36 (ChainAt.cons partextraL590k15h15_37 (ChainAt.cons partextraL590k15h15_38 (ChainAt.cons partextraL590k15h15_39 (ChainAt.cons partextraL590k15h15_40 (chainextraL590k15h15_41)))))))))))) (ChainAt.cons partextraL590k15h15_45 (ChainAt.cons partextraL590k15h15_46 (ChainAt.cons partextraL590k15h15_47 (ChainAt.cons partextraL590k15h15_48 (ChainAt.cons partextraL590k15h15_49 (ChainAt.cons partextraL590k15h15_50 (ChainAt.cons partextraL590k15h15_51 (ChainAt.cons partextraL590k15h15_52 (chainextraL590k15h15_53)))))))))

private theorem chainextraL590k15h15_27 : ChainAt false policyextraL590k15h15 15 15 41869 0 53480 :=
  ChainAt.cons partextraL590k15h15_27 (ChainAt.cons partextraL590k15h15_28 (chainextraL590k15h15_29))

private theorem partextraL590k15h15_54 : entry false policyextraL590k15h15 15 15 50620 46824 4 738275 53480 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_55 : entry false policyextraL590k15h15 15 15 46824 43510 4 687837 53480 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_56 : entry false policyextraL590k15h15 15 15 43510 40464 5 639885 53480 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_57 : entry false policyextraL590k15h15 15 15 40464 36690 5 591613 53480 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_58 : entry false policyextraL590k15h15 15 15 36690 31811 5 524049 53480 1000000 = true := by
  decide +kernel

private theorem partextraL590k15h15_59 : entry false policyextraL590k15h15 15 15 31811 20806 4 758609173832 53480 1000000 = true := by
  decide +kernel

private theorem chainextraL590k15h15_60 : ChainAt false policyextraL590k15h15 15 15 20806 53480 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20806) < 53480)

private theorem chainextraL590k15h15_59 : ChainAt false policyextraL590k15h15 15 15 31811 53480 1000000 :=
  ChainAt.cons partextraL590k15h15_59 (chainextraL590k15h15_60)

private theorem chainextraL590k15h15_21 : ChainAt false policyextraL590k15h15 15 15 50620 0 1000000 :=
  ChainAt.split (mid:=53480) (ChainAt.cons partextraL590k15h15_22 (ChainAt.cons partextraL590k15h15_23 (ChainAt.cons partextraL590k15h15_24 (ChainAt.cons partextraL590k15h15_25 (ChainAt.cons partextraL590k15h15_26 (chainextraL590k15h15_27)))))) (ChainAt.cons partextraL590k15h15_54 (ChainAt.cons partextraL590k15h15_55 (ChainAt.cons partextraL590k15h15_56 (ChainAt.cons partextraL590k15h15_57 (ChainAt.cons partextraL590k15h15_58 (chainextraL590k15h15_59))))))

private theorem chainextraL590k15h15_13 : ChainAt false policyextraL590k15h15 15 15 54582 0 1000000 :=
  ChainAt.cons partextraL590k15h15_13 (ChainAt.cons partextraL590k15h15_14 (ChainAt.cons partextraL590k15h15_15 (ChainAt.cons partextraL590k15h15_16 (ChainAt.cons partextraL590k15h15_17 (ChainAt.cons partextraL590k15h15_18 (ChainAt.cons partextraL590k15h15_19 (ChainAt.cons partextraL590k15h15_20 (chainextraL590k15h15_21))))))))

private theorem coverextraL590k15h15 : Covers false policyextraL590k15h15 15 15 :=
  ChainAt.cons partextraL590k15h15_0 (ChainAt.cons partextraL590k15h15_1 (ChainAt.cons partextraL590k15h15_2 (ChainAt.cons partextraL590k15h15_3 (ChainAt.cons partextraL590k15h15_4 (ChainAt.cons partextraL590k15h15_5 (ChainAt.cons partextraL590k15h15_6 (ChainAt.cons partextraL590k15h15_7 (ChainAt.cons partextraL590k15h15_8 (ChainAt.cons partextraL590k15h15_9 (ChainAt.cons partextraL590k15h15_10 (ChainAt.cons partextraL590k15h15_11 (ChainAt.cons partextraL590k15h15_12 (chainextraL590k15h15_13)))))))))))))

theorem rangeextraL590k15h15 : Section 590 603 15 15 :=
  section_of (k:=15) (H:=15) (N:=590) (M:=603) (p:=9355) (u:=99403) (P:=33780) coverextraL590k15h15 tollextraL590k15h15 gainextraL590k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
