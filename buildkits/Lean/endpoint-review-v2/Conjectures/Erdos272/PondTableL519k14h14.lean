module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 519 to 537, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL519k14h14 : Mid.Policy := ⟨519, 537, 37, 14, 9983, 99620, false⟩

private theorem gainL519k14h14 : WorstPoint.Gram.checkGain true 13 30706 519 19 = true := by
  decide +kernel

private theorem tollL519k14h14 : WorstPoint.crestToll policyL519k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL519k14h14_0 : entry false policyL519k14h14 14 14 254000 245154 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_1 : entry false policyL519k14h14 14 14 245154 238450 2 1985523 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_2 : entry false policyL519k14h14 14 14 238450 232553 2 1958255 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_3 : entry false policyL519k14h14 14 14 232553 227681 2 1933951 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_4 : entry false policyL519k14h14 14 14 227681 224503 2 1913639 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_5 : entry false policyL519k14h14 14 14 224503 222272 2 1900271 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_6 : entry false policyL519k14h14 14 14 222272 220461 2 1890831 0 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_8 : entry false policyL519k14h14 14 14 220461 200859 3 1883133 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_9 : entry false policyL519k14h14 14 14 200859 191498 3 1797693 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_10 : entry false policyL519k14h14 14 14 191498 187252 3 1755421 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_11 : entry false policyL519k14h14 14 14 187252 184618 3 1735907 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_12 : entry false policyL519k14h14 14 14 184618 179646 3 1723689 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_13 : entry false policyL519k14h14 14 14 179646 176032 3 1700389 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_14 : entry false policyL519k14h14 14 14 176032 173427 3 1683249 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_15 : entry false policyL519k14h14 14 14 173427 171157 3 1670785 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_16 : entry false policyL519k14h14 14 14 171157 169662 3 1659847 0 328131 = true := by
  decide +kernel

private theorem partL519k14h14_18 : entry false policyL519k14h14 14 14 169662 156674 3 1652603 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_19 : entry false policyL519k14h14 14 14 156674 147982 3 1588285 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_20 : entry false policyL519k14h14 14 14 147982 141645 3 1543739 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_21 : entry false policyL519k14h14 14 14 141645 136717 3 1510433 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_22 : entry false policyL519k14h14 14 14 136717 132816 3 1484013 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_23 : entry false policyL519k14h14 14 14 132816 129846 3 1462759 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_24 : entry false policyL519k14h14 14 14 129846 128094 3 1446369 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_25 : entry false policyL519k14h14 14 14 128094 126420 3 1436611 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_26 : entry false policyL519k14h14 14 14 126420 124906 3 1427225 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_27 : entry false policyL519k14h14 14 14 124906 118740 3 1418683 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_28 : entry false policyL519k14h14 14 14 118740 111411 3 1383349 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_29 : entry false policyL519k14h14 14 14 111411 103180 4 1340133 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_30 : entry false policyL519k14h14 14 14 103180 94995 4 1289867 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_31 : entry false policyL519k14h14 14 14 94995 88555 4 1237853 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_32 : entry false policyL519k14h14 14 14 88555 83356 4 1195329 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_33 : entry false policyL519k14h14 14 14 83356 79714 4 1159859 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_34 : entry false policyL519k14h14 14 14 79714 76900 4 1134349 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_35 : entry false policyL519k14h14 14 14 76900 75252 4 1114235 0 164065 = true := by
  decide +kernel

private theorem partL519k14h14_37 : entry false policyL519k14h14 14 14 75252 65539 4 1102285 0 81972 = true := by
  decide +kernel

private theorem partL519k14h14_38 : entry false policyL519k14h14 14 14 65539 58715 4 1029025 0 81972 = true := by
  decide +kernel

private theorem partL519k14h14_39 : entry false policyL519k14h14 14 14 58715 54149 4 974249 0 81972 = true := by
  decide +kernel

private theorem partL519k14h14_40 : entry false policyL519k14h14 14 14 54149 51256 4 935799 0 81972 = true := by
  decide +kernel

private theorem partL519k14h14_41 : entry false policyL519k14h14 14 14 51256 49457 4 910593 0 81972 = true := by
  decide +kernel

private theorem partL519k14h14_43 : entry false policyL519k14h14 14 14 49457 44710 4 894559 0 40986 = true := by
  decide +kernel

private theorem partL519k14h14_44 : entry false policyL519k14h14 14 14 44710 41622 4 850791 0 40986 = true := by
  decide +kernel

private theorem partL519k14h14_45 : entry false policyL519k14h14 14 14 41622 39912 4 821061 0 40986 = true := by
  decide +kernel

private theorem partL519k14h14_47 : entry false policyL519k14h14 14 14 39912 37206 4 804121 0 20493 = true := by
  decide +kernel

private theorem partL519k14h14_48 : entry false policyL519k14h14 14 14 37206 35596 4 776557 0 20493 = true := by
  decide +kernel

private theorem partL519k14h14_50 : entry false policyL519k14h14 14 14 35596 31649 4 938599698276 0 10246 = true := by
  decide +kernel

private theorem partL519k14h14_51 : entry false policyL519k14h14 14 14 31649 23812 4 956969673576 0 10246 = true := by
  decide +kernel

private theorem partL519k14h14_52 : entry false policyL519k14h14 14 14 23812 7866 4 994041616286 0 10246 = true := by
  decide +kernel

private theorem partL519k14h14_53 : entry false policyL519k14h14 14 14 7866 0 2 359762 0 10246 = true := by
  decide +kernel

private theorem partL519k14h14_54 : entry false policyL519k14h14 14 14 35596 31148 4 898219622272 10246 20493 = true := by
  decide +kernel

private theorem partL519k14h14_55 : entry false policyL519k14h14 14 14 31148 22249 4 918777589884 10246 20493 = true := by
  decide +kernel

private theorem partL519k14h14_56 : entry false policyL519k14h14 14 14 22249 3997 4 960663510022 10246 20493 = true := by
  decide +kernel

private theorem chainL519k14h14_57 : ChainAt false policyL519k14h14 14 14 3997 10246 20493 :=
  ChainAt.close (by decide +kernel : min 20493 (Maple.exteriorCost 3997) < 10246)

private theorem chainL519k14h14_49 : ChainAt false policyL519k14h14 14 14 35596 0 20493 :=
  ChainAt.split (mid:=10246) (ChainAt.cons partL519k14h14_50 (ChainAt.cons partL519k14h14_51 (ChainAt.cons partL519k14h14_52 (ChainAt.endAt partL519k14h14_53)))) (ChainAt.cons partL519k14h14_54 (ChainAt.cons partL519k14h14_55 (ChainAt.cons partL519k14h14_56 (chainL519k14h14_57))))

private theorem partL519k14h14_58 : entry false policyL519k14h14 14 14 39912 35972 4 736153 20493 40986 = true := by
  decide +kernel

private theorem partL519k14h14_59 : entry false policyL519k14h14 14 14 35972 33595 4 688863 20493 40986 = true := by
  decide +kernel

private theorem partL519k14h14_60 : entry false policyL519k14h14 14 14 33595 28899 4 867213525780 20493 40986 = true := by
  decide +kernel

private theorem partL519k14h14_61 : entry false policyL519k14h14 14 14 28899 19684 4 888879482696 20493 40986 = true := by
  decide +kernel

private theorem partL519k14h14_62 : entry false policyL519k14h14 14 14 19684 0 4 436730 20493 40986 = true := by
  decide +kernel

private theorem chainL519k14h14_46 : ChainAt false policyL519k14h14 14 14 39912 0 40986 :=
  ChainAt.split (mid:=20493) (ChainAt.cons partL519k14h14_47 (ChainAt.cons partL519k14h14_48 (chainL519k14h14_49))) (ChainAt.cons partL519k14h14_58 (ChainAt.cons partL519k14h14_59 (ChainAt.cons partL519k14h14_60 (ChainAt.cons partL519k14h14_61 (ChainAt.endAt partL519k14h14_62)))))

private theorem partL519k14h14_63 : entry false policyL519k14h14 14 14 49457 42565 4 772645 40986 81972 = true := by
  decide +kernel

private theorem partL519k14h14_64 : entry false policyL519k14h14 14 14 42565 38442 4 686867 40986 81972 = true := by
  decide +kernel

private theorem partL519k14h14_65 : entry false policyL519k14h14 14 14 38442 35769 4 629103 40986 81972 = true := by
  decide +kernel

private theorem partL519k14h14_66 : entry false policyL519k14h14 14 14 35769 33076 4 588109 40986 81972 = true := by
  decide +kernel

private theorem partL519k14h14_67 : entry false policyL519k14h14 14 14 33076 27058 4 543096 40986 81972 = true := by
  decide +kernel

private theorem partL519k14h14_68 : entry false policyL519k14h14 14 14 27058 10442 4 421278 40986 81972 = true := by
  decide +kernel

private theorem chainL519k14h14_69 : ChainAt false policyL519k14h14 14 14 10442 40986 81972 :=
  ChainAt.close (by decide +kernel : min 81972 (Maple.exteriorCost 10442) < 40986)

private theorem chainL519k14h14_42 : ChainAt false policyL519k14h14 14 14 49457 0 81972 :=
  ChainAt.split (mid:=40986) (ChainAt.cons partL519k14h14_43 (ChainAt.cons partL519k14h14_44 (ChainAt.cons partL519k14h14_45 (chainL519k14h14_46)))) (ChainAt.cons partL519k14h14_63 (ChainAt.cons partL519k14h14_64 (ChainAt.cons partL519k14h14_65 (ChainAt.cons partL519k14h14_66 (ChainAt.cons partL519k14h14_67 (ChainAt.cons partL519k14h14_68 (chainL519k14h14_69)))))))

private theorem chainL519k14h14_41 : ChainAt false policyL519k14h14 14 14 51256 0 81972 :=
  ChainAt.cons partL519k14h14_41 (chainL519k14h14_42)

private theorem partL519k14h14_70 : entry false policyL519k14h14 14 14 75252 62141 4 927321 81972 164065 = true := by
  decide +kernel

private theorem partL519k14h14_71 : entry false policyL519k14h14 14 14 62141 49648 4 773395 81972 164065 = true := by
  decide +kernel

private theorem partL519k14h14_72 : entry false policyL519k14h14 14 14 49648 38036 4 575725 81972 164065 = true := by
  decide +kernel

private theorem chainL519k14h14_73 : ChainAt false policyL519k14h14 14 14 38036 81972 164065 :=
  ChainAt.close (by decide +kernel : min 164065 (Maple.exteriorCost 38036) < 81972)

private theorem chainL519k14h14_36 : ChainAt false policyL519k14h14 14 14 75252 0 164065 :=
  ChainAt.split (mid:=81972) (ChainAt.cons partL519k14h14_37 (ChainAt.cons partL519k14h14_38 (ChainAt.cons partL519k14h14_39 (ChainAt.cons partL519k14h14_40 (chainL519k14h14_41))))) (ChainAt.cons partL519k14h14_70 (ChainAt.cons partL519k14h14_71 (ChainAt.cons partL519k14h14_72 (chainL519k14h14_73))))

private theorem chainL519k14h14_27 : ChainAt false policyL519k14h14 14 14 124906 0 164065 :=
  ChainAt.cons partL519k14h14_27 (ChainAt.cons partL519k14h14_28 (ChainAt.cons partL519k14h14_29 (ChainAt.cons partL519k14h14_30 (ChainAt.cons partL519k14h14_31 (ChainAt.cons partL519k14h14_32 (ChainAt.cons partL519k14h14_33 (ChainAt.cons partL519k14h14_34 (ChainAt.cons partL519k14h14_35 (chainL519k14h14_36)))))))))

private theorem partL519k14h14_74 : entry false policyL519k14h14 14 14 169662 150182 3 1561847 164065 328131 = true := by
  decide +kernel

private theorem partL519k14h14_75 : entry false policyL519k14h14 14 14 150182 127591 3 1427691 164065 328131 = true := by
  decide +kernel

private theorem partL519k14h14_76 : entry false policyL519k14h14 14 14 127591 108251 4 1247793 164065 328131 = true := by
  decide +kernel

private theorem partL519k14h14_77 : entry false policyL519k14h14 14 14 108251 85123 4 1059193 164065 328131 = true := by
  decide +kernel

private theorem partL519k14h14_78 : entry false policyL519k14h14 14 14 85123 58109 4 729513 164065 328131 = true := by
  decide +kernel

private theorem chainL519k14h14_79 : ChainAt false policyL519k14h14 14 14 58109 164065 328131 :=
  ChainAt.close (by decide +kernel : min 328131 (Maple.exteriorCost 58109) < 164065)

private theorem chainL519k14h14_17 : ChainAt false policyL519k14h14 14 14 169662 0 328131 :=
  ChainAt.split (mid:=164065) (ChainAt.cons partL519k14h14_18 (ChainAt.cons partL519k14h14_19 (ChainAt.cons partL519k14h14_20 (ChainAt.cons partL519k14h14_21 (ChainAt.cons partL519k14h14_22 (ChainAt.cons partL519k14h14_23 (ChainAt.cons partL519k14h14_24 (ChainAt.cons partL519k14h14_25 (ChainAt.cons partL519k14h14_26 (chainL519k14h14_27)))))))))) (ChainAt.cons partL519k14h14_74 (ChainAt.cons partL519k14h14_75 (ChainAt.cons partL519k14h14_76 (ChainAt.cons partL519k14h14_77 (ChainAt.cons partL519k14h14_78 (chainL519k14h14_79))))))

private theorem chainL519k14h14_13 : ChainAt false policyL519k14h14 14 14 179646 0 328131 :=
  ChainAt.cons partL519k14h14_13 (ChainAt.cons partL519k14h14_14 (ChainAt.cons partL519k14h14_15 (ChainAt.cons partL519k14h14_16 (chainL519k14h14_17))))

private theorem partL519k14h14_80 : entry false policyL519k14h14 14 14 220461 185019 3 1815823 328131 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_81 : entry false policyL519k14h14 14 14 185019 149381 3 1536441 328131 1000000 = true := by
  decide +kernel

private theorem partL519k14h14_82 : entry false policyL519k14h14 14 14 149381 107436 4 1103675 328131 1000000 = true := by
  decide +kernel

private theorem chainL519k14h14_83 : ChainAt false policyL519k14h14 14 14 107436 328131 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 107436) < 328131)

private theorem chainL519k14h14_7 : ChainAt false policyL519k14h14 14 14 220461 0 1000000 :=
  ChainAt.split (mid:=328131) (ChainAt.cons partL519k14h14_8 (ChainAt.cons partL519k14h14_9 (ChainAt.cons partL519k14h14_10 (ChainAt.cons partL519k14h14_11 (ChainAt.cons partL519k14h14_12 (chainL519k14h14_13)))))) (ChainAt.cons partL519k14h14_80 (ChainAt.cons partL519k14h14_81 (ChainAt.cons partL519k14h14_82 (chainL519k14h14_83))))

private theorem coverL519k14h14 : Covers false policyL519k14h14 14 14 :=
  ChainAt.cons partL519k14h14_0 (ChainAt.cons partL519k14h14_1 (ChainAt.cons partL519k14h14_2 (ChainAt.cons partL519k14h14_3 (ChainAt.cons partL519k14h14_4 (ChainAt.cons partL519k14h14_5 (ChainAt.cons partL519k14h14_6 (chainL519k14h14_7)))))))

theorem rangeL519k14h14 : Section 519 537 14 14 :=
  section_of (N:=519) (M:=537) (k:=14) (H:=14) (p:=9983) (u:=99620) (P:=30706) coverL519k14h14 tollL519k14h14 gainL519k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
