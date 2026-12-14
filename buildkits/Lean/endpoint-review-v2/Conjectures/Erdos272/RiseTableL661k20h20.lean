module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL661k20h20 : Mid.Policy := ⟨661, 689, 8, 5, 10359, 103017, false⟩

private theorem gainL661k20h20 : WorstPoint.Gram.checkGain true 19 48351 661 29 = true := by
  decide +kernel

private theorem tollL661k20h20 : WorstPoint.hitToll policyL661k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL661k20h20_0 : entry false policyL661k20h20 20 20 254000 160540 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_1 : entry false policyL661k20h20 20 20 160540 146414 5 1605899 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_2 : entry false policyL661k20h20 20 20 146414 139315 5 1533765 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_3 : entry false policyL661k20h20 20 20 139315 135562 5 1496199 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_4 : entry false policyL661k20h20 20 20 135562 133601 5 1475951 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_5 : entry false policyL661k20h20 20 20 133601 132533 5 1465261 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_6 : entry false policyL661k20h20 20 20 132533 132038 5 1459405 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_7 : entry false policyL661k20h20 20 20 132038 131743 5 1456683 0 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_9 : entry false policyL661k20h20 20 20 131743 122926 5 1455059 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_10 : entry false policyL661k20h20 20 20 122926 115212 5 1405635 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_11 : entry false policyL661k20h20 20 20 115212 109796 5 1360917 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_12 : entry false policyL661k20h20 20 20 109796 106524 5 1328621 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_13 : entry false policyL661k20h20 20 20 106524 104868 5 1308723 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_14 : entry false policyL661k20h20 20 20 104868 103893 5 1298535 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_15 : entry false policyL661k20h20 20 20 103893 103398 5 1292499 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_16 : entry false policyL661k20h20 20 20 103398 103151 5 1289425 0 156115 = true := by
  decide +kernel

private theorem partL661k20h20_18 : entry false policyL661k20h20 20 20 103151 99013 5 1287887 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_19 : entry false policyL661k20h20 20 20 99013 94380 5 1261854 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_20 : entry false policyL661k20h20 20 20 94380 88106 5 1232054 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_21 : entry false policyL661k20h20 20 20 88106 79487 5 1190508 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_22 : entry false policyL661k20h20 20 20 79487 67844 5 1130938 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_23 : entry false policyL661k20h20 20 20 67844 52118 5 1045076 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_24 : entry false policyL661k20h20 20 20 52118 30170 5 916376 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_25 : entry false policyL661k20h20 20 20 30170 0 4 697982 0 78057 = true := by
  decide +kernel

private theorem partL661k20h20_26 : entry false policyL661k20h20 20 20 103151 100400 5 1184173 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_27 : entry false policyL661k20h20 20 20 100400 98122 5 1162468 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_28 : entry false policyL661k20h20 20 20 98122 95120 5 1144134 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_29 : entry false policyL661k20h20 20 20 95120 91051 5 1119438 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_30 : entry false policyL661k20h20 20 20 91051 85632 5 1084912 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_31 : entry false policyL661k20h20 20 20 85632 78367 5 1036828 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_32 : entry false policyL661k20h20 20 20 78367 68643 5 967886 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_33 : entry false policyL661k20h20 20 20 68643 54843 5 865150 78057 156115 = true := by
  decide +kernel

private theorem partL661k20h20_34 : entry false policyL661k20h20 20 20 54843 32193 5 686006 78057 156115 = true := by
  decide +kernel

private theorem chainL661k20h20_35 : ChainAt false policyL661k20h20 20 20 32193 78057 156115 :=
  ChainAt.close (by decide +kernel : min 156115 (Maple.exteriorCost 32193) < 78057)

private theorem chainL661k20h20_17 : ChainAt false policyL661k20h20 20 20 103151 0 156115 :=
  ChainAt.split (mid:=78057) (ChainAt.cons partL661k20h20_18 (ChainAt.cons partL661k20h20_19 (ChainAt.cons partL661k20h20_20 (ChainAt.cons partL661k20h20_21 (ChainAt.cons partL661k20h20_22 (ChainAt.cons partL661k20h20_23 (ChainAt.cons partL661k20h20_24 (ChainAt.endAt partL661k20h20_25)))))))) (ChainAt.cons partL661k20h20_26 (ChainAt.cons partL661k20h20_27 (ChainAt.cons partL661k20h20_28 (ChainAt.cons partL661k20h20_29 (ChainAt.cons partL661k20h20_30 (ChainAt.cons partL661k20h20_31 (ChainAt.cons partL661k20h20_32 (ChainAt.cons partL661k20h20_33 (ChainAt.cons partL661k20h20_34 (chainL661k20h20_35))))))))))

private theorem chainL661k20h20_13 : ChainAt false policyL661k20h20 20 20 106524 0 156115 :=
  ChainAt.cons partL661k20h20_13 (ChainAt.cons partL661k20h20_14 (ChainAt.cons partL661k20h20_15 (ChainAt.cons partL661k20h20_16 (chainL661k20h20_17))))

private theorem partL661k20h20_36 : entry false policyL661k20h20 20 20 131743 121159 5 1293417 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_37 : entry false policyL661k20h20 20 20 121159 113449 5 1202625 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_38 : entry false policyL661k20h20 20 20 113449 107536 5 1130141 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_39 : entry false policyL661k20h20 20 20 107536 102998 5 1069849 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_40 : entry false policyL661k20h20 20 20 102998 99327 5 1020085 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_41 : entry false policyL661k20h20 20 20 99327 95759 5 977096 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_42 : entry false policyL661k20h20 20 20 95759 90166 5 932450 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_43 : entry false policyL661k20h20 20 20 90166 81379 5 855082 156115 1000000 = true := by
  decide +kernel

private theorem partL661k20h20_44 : entry false policyL661k20h20 20 20 81379 66294 5 703544 156115 1000000 = true := by
  decide +kernel

private theorem chainL661k20h20_45 : ChainAt false policyL661k20h20 20 20 66294 156115 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 66294) < 156115)

private theorem chainL661k20h20_40 : ChainAt false policyL661k20h20 20 20 102998 156115 1000000 :=
  ChainAt.cons partL661k20h20_40 (ChainAt.cons partL661k20h20_41 (ChainAt.cons partL661k20h20_42 (ChainAt.cons partL661k20h20_43 (ChainAt.cons partL661k20h20_44 (chainL661k20h20_45)))))

private theorem chainL661k20h20_8 : ChainAt false policyL661k20h20 20 20 131743 0 1000000 :=
  ChainAt.split (mid:=156115) (ChainAt.cons partL661k20h20_9 (ChainAt.cons partL661k20h20_10 (ChainAt.cons partL661k20h20_11 (ChainAt.cons partL661k20h20_12 (chainL661k20h20_13))))) (ChainAt.cons partL661k20h20_36 (ChainAt.cons partL661k20h20_37 (ChainAt.cons partL661k20h20_38 (ChainAt.cons partL661k20h20_39 (chainL661k20h20_40)))))

private theorem coverL661k20h20 : Covers false policyL661k20h20 20 20 :=
  ChainAt.cons partL661k20h20_0 (ChainAt.cons partL661k20h20_1 (ChainAt.cons partL661k20h20_2 (ChainAt.cons partL661k20h20_3 (ChainAt.cons partL661k20h20_4 (ChainAt.cons partL661k20h20_5 (ChainAt.cons partL661k20h20_6 (ChainAt.cons partL661k20h20_7 (chainL661k20h20_8))))))))

theorem rangeL661k20h20 : Section 661 689 20 20 :=
  section_of (p:=10359) (u:=103017) (P:=48351) coverL661k20h20 tollL661k20h20 gainL661k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
