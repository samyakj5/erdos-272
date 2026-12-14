module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 646, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k22h22 : Mid.Policy := ⟨632, 646, 8, 5, 11357, 101211, false⟩

private theorem gainW632k22h22 : WorstPoint.Gram.checkGain false 22 44506 632 15 = true := by
  decide +kernel

private theorem tollW632k22h22 : WorstPoint.hitToll policyW632k22h22 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k22h22_0 : entry false policyW632k22h22 22 22 254000 179316 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_1 : entry false policyW632k22h22 22 22 179316 174725 6 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_2 : entry false policyW632k22h22 22 22 174725 173657 5 1675207 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_3 : entry false policyW632k22h22 22 22 173657 172749 5 1670088 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_4 : entry false policyW632k22h22 22 22 172749 171810 5 1665724 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_5 : entry false policyW632k22h22 22 22 171810 170841 5 1661200 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_6 : entry false policyW632k22h22 22 22 170841 169920 5 1656518 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_7 : entry false policyW632k22h22 22 22 169920 169017 5 1652056 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_8 : entry false policyW632k22h22 22 22 169017 168095 5 1647668 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_9 : entry false policyW632k22h22 22 22 168095 167225 5 1643176 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_10 : entry false policyW632k22h22 22 22 167225 166402 5 1638928 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_11 : entry false policyW632k22h22 22 22 166402 165590 5 1634898 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_12 : entry false policyW632k22h22 22 22 165590 164600 5 1630912 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_13 : entry false policyW632k22h22 22 22 164600 163510 5 1626038 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_14 : entry false policyW632k22h22 22 22 163510 162375 5 1620656 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_15 : entry false policyW632k22h22 22 22 162375 161007 5 1615032 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_16 : entry false policyW632k22h22 22 22 161007 159478 5 1608228 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_17 : entry false policyW632k22h22 22 22 159478 157794 5 1600588 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_18 : entry false policyW632k22h22 22 22 157794 155963 5 1592132 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_19 : entry false policyW632k22h22 22 22 155963 153953 5 1582888 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_20 : entry false policyW632k22h22 22 22 153953 151691 5 1572674 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_21 : entry false policyW632k22h22 22 22 151691 149126 5 1561102 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_22 : entry false policyW632k22h22 22 22 149126 146106 5 1547874 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_23 : entry false policyW632k22h22 22 22 146106 142687 5 1532154 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_24 : entry false policyW632k22h22 22 22 142687 138774 5 1514158 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_25 : entry false policyW632k22h22 22 22 138774 134246 5 1493296 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_26 : entry false policyW632k22h22 22 22 134246 129110 5 1468784 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_27 : entry false policyW632k22h22 22 22 129110 123168 5 1440476 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_28 : entry false policyW632k22h22 22 22 123168 111180 5 1407012 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_29 : entry false policyW632k22h22 22 22 111180 94282 5 1336948 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_30 : entry false policyW632k22h22 22 22 94282 70512 5 1231416 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_31 : entry false policyW632k22h22 22 22 70512 40956 5 1065364 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_32 : entry false policyW632k22h22 22 22 40956 723 5 812704 0 1000000 = true := by
  decide +kernel

private theorem partW632k22h22_33 : entry false policyW632k22h22 22 22 723 0 2 110756 0 1000000 = true := by
  decide +kernel

private theorem chainW632k22h22_27 : ChainAt false policyW632k22h22 22 22 129110 0 1000000 :=
  ChainAt.cons partW632k22h22_27 (ChainAt.cons partW632k22h22_28 (ChainAt.cons partW632k22h22_29 (ChainAt.cons partW632k22h22_30 (ChainAt.cons partW632k22h22_31 (ChainAt.cons partW632k22h22_32 (ChainAt.endAt partW632k22h22_33))))))

private theorem chainW632k22h22_13 : ChainAt false policyW632k22h22 22 22 164600 0 1000000 :=
  ChainAt.cons partW632k22h22_13 (ChainAt.cons partW632k22h22_14 (ChainAt.cons partW632k22h22_15 (ChainAt.cons partW632k22h22_16 (ChainAt.cons partW632k22h22_17 (ChainAt.cons partW632k22h22_18 (ChainAt.cons partW632k22h22_19 (ChainAt.cons partW632k22h22_20 (ChainAt.cons partW632k22h22_21 (ChainAt.cons partW632k22h22_22 (ChainAt.cons partW632k22h22_23 (ChainAt.cons partW632k22h22_24 (ChainAt.cons partW632k22h22_25 (ChainAt.cons partW632k22h22_26 (chainW632k22h22_27))))))))))))))

private theorem coverW632k22h22 : Covers false policyW632k22h22 22 22 :=
  ChainAt.cons partW632k22h22_0 (ChainAt.cons partW632k22h22_1 (ChainAt.cons partW632k22h22_2 (ChainAt.cons partW632k22h22_3 (ChainAt.cons partW632k22h22_4 (ChainAt.cons partW632k22h22_5 (ChainAt.cons partW632k22h22_6 (ChainAt.cons partW632k22h22_7 (ChainAt.cons partW632k22h22_8 (ChainAt.cons partW632k22h22_9 (ChainAt.cons partW632k22h22_10 (ChainAt.cons partW632k22h22_11 (ChainAt.cons partW632k22h22_12 (chainW632k22h22_13)))))))))))))

theorem rangeW632k22h22 : Section false 632 646 22 22 :=
  section_of (p:=11357) (u:=101211) (P:=44506) coverW632k22h22 tollW632k22h22 gainW632k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
