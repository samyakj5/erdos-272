module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k23h23 : Mid.Policy := ⟨950, 999, 8, 5, 7948, 97716, false⟩

private theorem gainW950k23h23 : WorstPoint.Gram.checkGain false 23 52021 950 50 = true := by
  decide +kernel

private theorem tollW950k23h23 : WorstPoint.hitToll policyW950k23h23 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k23h23_0 : entry false policyW950k23h23 23 23 254000 141375 5 999 = true := by
  decide +kernel

private theorem partW950k23h23_1 : entry false policyW950k23h23 23 23 141375 124393 5 999 = true := by
  decide +kernel

private theorem partW950k23h23_2 : entry false policyW950k23h23 23 23 124393 113463 5 999 = true := by
  decide +kernel

private theorem partW950k23h23_3 : entry false policyW950k23h23 23 23 113463 105511 5 999 = true := by
  decide +kernel

private theorem partW950k23h23_4 : entry false policyW950k23h23 23 23 105511 87717 6 999 = true := by
  decide +kernel

private theorem partW950k23h23_5 : entry false policyW950k23h23 23 23 87717 78518 6 999 = true := by
  decide +kernel

private theorem partW950k23h23_6 : entry false policyW950k23h23 23 23 78518 69530 5 0 = true := by
  decide +kernel

private theorem partW950k23h23_7 : entry false policyW950k23h23 23 23 69530 57430 5 0 = true := by
  decide +kernel

private theorem partW950k23h23_8 : entry false policyW950k23h23 23 23 57430 40534 5 0 = true := by
  decide +kernel

private theorem partW950k23h23_9 : entry false policyW950k23h23 23 23 40534 15998 5 0 = true := by
  decide +kernel

private theorem partW950k23h23_10 : entry false policyW950k23h23 23 23 15998 0 2 0 = true := by
  decide +kernel

private theorem coverW950k23h23 : Covers false policyW950k23h23 23 23 :=
  ChainAt.cons partW950k23h23_0 (ChainAt.cons partW950k23h23_1 (ChainAt.cons partW950k23h23_2 (ChainAt.cons partW950k23h23_3 (ChainAt.cons partW950k23h23_4 (ChainAt.cons partW950k23h23_5 (ChainAt.cons partW950k23h23_6 (ChainAt.cons partW950k23h23_7 (ChainAt.cons partW950k23h23_8 (ChainAt.cons partW950k23h23_9 (ChainAt.endAt partW950k23h23_10))))))))))

theorem rangeW950k23h23 : Section false 950 999 23 23 :=
  section_of (p:=7948) (u:=97716) (P:=52021) coverW950k23h23 tollW950k23h23 gainW950k23h23
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
