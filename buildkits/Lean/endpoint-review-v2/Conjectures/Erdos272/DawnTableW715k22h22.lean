module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW715k22h22 : Mid.Policy := ⟨715, 739, 8, 5, 10114, 99730, false⟩

private theorem gainW715k22h22 : WorstPoint.Gram.checkGain false 22 45787 715 25 = true := by
  decide +kernel

private theorem tollW715k22h22 : WorstPoint.hitToll policyW715k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW715k22h22_0 : entry false policyW715k22h22 22 22 254000 160735 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_1 : entry false policyW715k22h22 22 22 160735 148936 5 1606873 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_2 : entry false policyW715k22h22 22 22 148936 144541 5 1546891 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_3 : entry false policyW715k22h22 22 22 144541 142819 5 1523943 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_4 : entry false policyW715k22h22 22 22 142819 142237 5 1514859 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_5 : entry false policyW715k22h22 22 22 142237 142012 5 1511775 0 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_7 : entry false policyW715k22h22 22 22 142012 133607 6 1510581 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_8 : entry false policyW715k22h22 22 22 133607 129926 5 1465292 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_9 : entry false policyW715k22h22 22 22 129926 125893 5 1445010 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_10 : entry false policyW715k22h22 22 22 125893 121644 5 1422458 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_11 : entry false policyW715k22h22 22 22 121644 112487 5 1398300 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_12 : entry false policyW715k22h22 22 22 112487 99833 5 1344764 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_13 : entry false policyW715k22h22 22 22 99833 85064 5 1267056 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_14 : entry false policyW715k22h22 22 22 85064 68745 5 1169830 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_15 : entry false policyW715k22h22 22 22 68745 48713 5 1051972 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_16 : entry false policyW715k22h22 22 22 48713 20457 5 886042 0 171385 = true := by
  decide +kernel

private theorem partW715k22h22_17 : entry false policyW715k22h22 22 22 20457 0 2 575312 0 171385 = true := by
  decide +kernel

private theorem chainW715k22h22_13 : ChainAt false policyW715k22h22 22 22 99833 0 171385 :=
  ChainAt.cons partW715k22h22_13 (ChainAt.cons partW715k22h22_14 (ChainAt.cons partW715k22h22_15 (ChainAt.cons partW715k22h22_16 (ChainAt.endAt partW715k22h22_17))))

private theorem partW715k22h22_18 : entry false policyW715k22h22 22 22 142012 135463 5 1510581 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_19 : entry false policyW715k22h22 22 22 135463 132099 5 1475413 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_20 : entry false policyW715k22h22 22 22 132099 130340 5 1457019 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_21 : entry false policyW715k22h22 22 22 130340 128200 5 1447306 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_22 : entry false policyW715k22h22 22 22 128200 125636 5 1435402 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_23 : entry false policyW715k22h22 22 22 125636 122515 5 1421008 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_24 : entry false policyW715k22h22 22 22 122515 118637 5 1403286 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_25 : entry false policyW715k22h22 22 22 118637 113580 5 1380950 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_26 : entry false policyW715k22h22 22 22 113580 106994 5 1351266 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_27 : entry false policyW715k22h22 22 22 106994 94653 5 1311598 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_28 : entry false policyW715k22h22 22 22 94653 78938 5 1233830 171385 1000000 = true := by
  decide +kernel

private theorem partW715k22h22_29 : entry false policyW715k22h22 22 22 78938 55130 5 1127038 171385 1000000 = true := by
  decide +kernel

private theorem chainW715k22h22_30 : ChainAt false policyW715k22h22 22 22 55130 171385 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 55130) < 171385)

private theorem chainW715k22h22_24 : ChainAt false policyW715k22h22 22 22 122515 171385 1000000 :=
  ChainAt.cons partW715k22h22_24 (ChainAt.cons partW715k22h22_25 (ChainAt.cons partW715k22h22_26 (ChainAt.cons partW715k22h22_27 (ChainAt.cons partW715k22h22_28 (ChainAt.cons partW715k22h22_29 (chainW715k22h22_30))))))

private theorem chainW715k22h22_6 : ChainAt false policyW715k22h22 22 22 142012 0 1000000 :=
  ChainAt.split (mid:=171385) (ChainAt.cons partW715k22h22_7 (ChainAt.cons partW715k22h22_8 (ChainAt.cons partW715k22h22_9 (ChainAt.cons partW715k22h22_10 (ChainAt.cons partW715k22h22_11 (ChainAt.cons partW715k22h22_12 (chainW715k22h22_13))))))) (ChainAt.cons partW715k22h22_18 (ChainAt.cons partW715k22h22_19 (ChainAt.cons partW715k22h22_20 (ChainAt.cons partW715k22h22_21 (ChainAt.cons partW715k22h22_22 (ChainAt.cons partW715k22h22_23 (chainW715k22h22_24)))))))

private theorem coverW715k22h22 : Covers false policyW715k22h22 22 22 :=
  ChainAt.cons partW715k22h22_0 (ChainAt.cons partW715k22h22_1 (ChainAt.cons partW715k22h22_2 (ChainAt.cons partW715k22h22_3 (ChainAt.cons partW715k22h22_4 (ChainAt.cons partW715k22h22_5 (chainW715k22h22_6))))))

theorem rangeW715k22h22 : Section false 715 739 22 22 :=
  section_of (p:=10114) (u:=99730) (P:=45787) coverW715k22h22 tollW715k22h22 gainW715k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
