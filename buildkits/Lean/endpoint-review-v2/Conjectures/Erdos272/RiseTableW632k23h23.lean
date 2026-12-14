module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k23h23 : Mid.Policy := ⟨632, 689, 8, 5, 12016, 100721, false⟩

private theorem gainW632k23h23 : WorstPoint.Gram.checkGain false 23 45773 632 58 = true := by
  decide +kernel

private theorem tollW632k23h23 : WorstPoint.hitToll policyW632k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k23h23_0 : entry false policyW632k23h23 23 23 254000 185666 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_1 : entry false policyW632k23h23 23 23 185666 184902 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_2 : entry false policyW632k23h23 23 23 184902 180923 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_3 : entry false policyW632k23h23 23 23 180923 178301 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_4 : entry false policyW632k23h23 23 23 178301 176406 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_5 : entry false policyW632k23h23 23 23 176406 175031 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_6 : entry false policyW632k23h23 23 23 175031 173930 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_7 : entry false policyW632k23h23 23 23 173930 170489 5 1671398 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_8 : entry false policyW632k23h23 23 23 170489 167214 5 1654814 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_9 : entry false policyW632k23h23 23 23 167214 164035 5 1638874 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_10 : entry false policyW632k23h23 23 23 164035 160570 5 1623250 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_11 : entry false policyW632k23h23 23 23 160570 156827 5 1606048 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_12 : entry false policyW632k23h23 23 23 156827 152765 5 1587256 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_13 : entry false policyW632k23h23 23 23 152765 148272 5 1566608 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_14 : entry false policyW632k23h23 23 23 148272 143251 5 1543446 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_15 : entry false policyW632k23h23 23 23 143251 137664 5 1517142 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_16 : entry false policyW632k23h23 23 23 137664 131341 5 1487324 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_17 : entry false policyW632k23h23 23 23 131341 124203 5 1452840 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_18 : entry false policyW632k23h23 23 23 124203 111156 5 1412898 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_19 : entry false policyW632k23h23 23 23 111156 92690 5 1336804 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_20 : entry false policyW632k23h23 23 23 92690 67132 5 1221002 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_21 : entry false policyW632k23h23 23 23 67132 35812 5 1039594 0 1000000 = true := by
  decide +kernel

private theorem partW632k23h23_22 : entry false policyW632k23h23 23 23 35812 0 4 760164 0 1000000 = true := by
  decide +kernel

private theorem chainW632k23h23_13 : ChainAt false policyW632k23h23 23 23 152765 0 1000000 :=
  ChainAt.cons partW632k23h23_13 (ChainAt.cons partW632k23h23_14 (ChainAt.cons partW632k23h23_15 (ChainAt.cons partW632k23h23_16 (ChainAt.cons partW632k23h23_17 (ChainAt.cons partW632k23h23_18 (ChainAt.cons partW632k23h23_19 (ChainAt.cons partW632k23h23_20 (ChainAt.cons partW632k23h23_21 (ChainAt.endAt partW632k23h23_22)))))))))

private theorem coverW632k23h23 : Covers false policyW632k23h23 23 23 :=
  ChainAt.cons partW632k23h23_0 (ChainAt.cons partW632k23h23_1 (ChainAt.cons partW632k23h23_2 (ChainAt.cons partW632k23h23_3 (ChainAt.cons partW632k23h23_4 (ChainAt.cons partW632k23h23_5 (ChainAt.cons partW632k23h23_6 (ChainAt.cons partW632k23h23_7 (ChainAt.cons partW632k23h23_8 (ChainAt.cons partW632k23h23_9 (ChainAt.cons partW632k23h23_10 (ChainAt.cons partW632k23h23_11 (ChainAt.cons partW632k23h23_12 (chainW632k23h23_13)))))))))))))

theorem rangeW632k23h23 : Section false 632 689 23 23 :=
  section_of (p:=12016) (u:=100721) (P:=45773) coverW632k23h23 tollW632k23h23 gainW632k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
