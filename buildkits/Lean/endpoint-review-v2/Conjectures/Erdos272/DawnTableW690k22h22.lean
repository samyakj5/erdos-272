module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 714, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k22h22 : Mid.Policy := ⟨690, 714, 8, 5, 10465, 100169, false⟩

private theorem gainW690k22h22 : WorstPoint.Gram.checkGain false 22 45669 690 25 = true := by
  decide +kernel

private theorem tollW690k22h22 : WorstPoint.hitToll policyW690k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k22h22_0 : entry false policyW690k22h22 22 22 254000 166166 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_1 : entry false policyW690k22h22 22 22 166166 156925 5 1633741 0 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_2 : entry false policyW690k22h22 22 22 156925 153471 5 1587753 0 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_3 : entry false policyW690k22h22 22 22 153471 152255 5 1570217 0 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_4 : entry false policyW690k22h22 22 22 152255 151807 5 1563997 0 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_6 : entry false policyW690k22h22 22 22 151807 142665 6 1561699 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_7 : entry false policyW690k22h22 22 22 142665 138546 5 1514042 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_8 : entry false policyW690k22h22 22 22 138546 134085 5 1492072 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_9 : entry false policyW690k22h22 22 22 134085 129362 5 1467906 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_10 : entry false policyW690k22h22 22 22 129362 124472 5 1441878 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_11 : entry false policyW690k22h22 22 22 124472 115251 5 1414424 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_12 : entry false policyW690k22h22 22 22 115251 102331 5 1361146 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_13 : entry false policyW690k22h22 22 22 102331 87161 5 1282770 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_14 : entry false policyW690k22h22 22 22 87161 70648 5 1184122 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_15 : entry false policyW690k22h22 22 22 70648 50125 5 1066388 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_16 : entry false policyW690k22h22 22 22 50125 21609 5 898746 0 186643 = true := by
  decide +kernel

private theorem partW690k22h22_17 : entry false policyW690k22h22 22 22 21609 0 2 591202 0 186643 = true := by
  decide +kernel

private theorem chainW690k22h22_13 : ChainAt false policyW690k22h22 22 22 102331 0 186643 :=
  ChainAt.cons partW690k22h22_13 (ChainAt.cons partW690k22h22_14 (ChainAt.cons partW690k22h22_15 (ChainAt.cons partW690k22h22_16 (ChainAt.endAt partW690k22h22_17))))

private theorem partW690k22h22_18 : entry false policyW690k22h22 22 22 151807 146031 5 1561699 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_19 : entry false policyW690k22h22 22 22 146031 142992 5 1531763 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_20 : entry false policyW690k22h22 22 22 142992 141466 5 1515773 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_21 : entry false policyW690k22h22 22 22 141466 140067 5 1507680 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_22 : entry false policyW690k22h22 22 22 140067 138370 5 1500222 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_23 : entry false policyW690k22h22 22 22 138370 136123 5 1491126 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_24 : entry false policyW690k22h22 22 22 136123 133493 5 1478996 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_25 : entry false policyW690k22h22 22 22 133493 130180 5 1464668 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_26 : entry false policyW690k22h22 22 22 130180 126118 5 1446420 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_27 : entry false policyW690k22h22 22 22 126118 121142 5 1423724 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_28 : entry false policyW690k22h22 22 22 121142 114735 5 1395420 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_29 : entry false policyW690k22h22 22 22 114735 106380 5 1358104 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_30 : entry false policyW690k22h22 22 22 106380 91879 5 1307838 186643 1000000 = true := by
  decide +kernel

private theorem partW690k22h22_31 : entry false policyW690k22h22 22 22 91879 72491 5 1215662 186643 1000000 = true := by
  decide +kernel

private theorem chainW690k22h22_32 : ChainAt false policyW690k22h22 22 22 72491 186643 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 72491) < 186643)

private theorem chainW690k22h22_25 : ChainAt false policyW690k22h22 22 22 133493 186643 1000000 :=
  ChainAt.cons partW690k22h22_25 (ChainAt.cons partW690k22h22_26 (ChainAt.cons partW690k22h22_27 (ChainAt.cons partW690k22h22_28 (ChainAt.cons partW690k22h22_29 (ChainAt.cons partW690k22h22_30 (ChainAt.cons partW690k22h22_31 (chainW690k22h22_32)))))))

private theorem chainW690k22h22_5 : ChainAt false policyW690k22h22 22 22 151807 0 1000000 :=
  ChainAt.split (mid:=186643) (ChainAt.cons partW690k22h22_6 (ChainAt.cons partW690k22h22_7 (ChainAt.cons partW690k22h22_8 (ChainAt.cons partW690k22h22_9 (ChainAt.cons partW690k22h22_10 (ChainAt.cons partW690k22h22_11 (ChainAt.cons partW690k22h22_12 (chainW690k22h22_13)))))))) (ChainAt.cons partW690k22h22_18 (ChainAt.cons partW690k22h22_19 (ChainAt.cons partW690k22h22_20 (ChainAt.cons partW690k22h22_21 (ChainAt.cons partW690k22h22_22 (ChainAt.cons partW690k22h22_23 (ChainAt.cons partW690k22h22_24 (chainW690k22h22_25))))))))

private theorem coverW690k22h22 : Covers false policyW690k22h22 22 22 :=
  ChainAt.cons partW690k22h22_0 (ChainAt.cons partW690k22h22_1 (ChainAt.cons partW690k22h22_2 (ChainAt.cons partW690k22h22_3 (ChainAt.cons partW690k22h22_4 (chainW690k22h22_5)))))

theorem rangeW690k22h22 : Section false 690 714 22 22 :=
  section_of (p:=10465) (u:=100169) (P:=45669) coverW690k22h22 tollW690k22h22 gainW690k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
