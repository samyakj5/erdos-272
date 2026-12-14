module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k17h17 : Mid.Policy := ⟨950, 999, 8, 5, 6622, 94619, false⟩

private theorem gainW950k17h17 : WorstPoint.Gram.checkGain false 17 39643 950 50 = true := by
  decide +kernel

private theorem tollW950k17h17 : WorstPoint.hitToll policyW950k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k17h17_0 : entry false policyW950k17h17 17 17 254000 122466 3 999 = true := by
  decide +kernel

private theorem partW950k17h17_1 : entry false policyW950k17h17 17 17 122466 94380 3 999 = true := by
  decide +kernel

private theorem partW950k17h17_2 : entry false policyW950k17h17 17 17 94380 60748 4 999 = true := by
  decide +kernel

private theorem partW950k17h17_3 : entry false policyW950k17h17 17 17 60748 40805 4 999 = true := by
  decide +kernel

private theorem partW950k17h17_4 : entry false policyW950k17h17 17 17 40805 28435 4 999 = true := by
  decide +kernel

private theorem partW950k17h17_5 : entry false policyW950k17h17 17 17 28435 20109 4 999 = true := by
  decide +kernel

private theorem partW950k17h17_6 : entry false policyW950k17h17 17 17 20109 13217 4 999 = true := by
  decide +kernel

private theorem partW950k17h17_7 : entry false policyW950k17h17 17 17 13217 0 4 0 = true := by
  decide +kernel

private theorem coverW950k17h17 : Covers false policyW950k17h17 17 17 :=
  ChainAt.cons partW950k17h17_0 (ChainAt.cons partW950k17h17_1 (ChainAt.cons partW950k17h17_2 (ChainAt.cons partW950k17h17_3 (ChainAt.cons partW950k17h17_4 (ChainAt.cons partW950k17h17_5 (ChainAt.cons partW950k17h17_6 (ChainAt.endAt partW950k17h17_7)))))))

theorem rangeW950k17h17 : Section false 950 999 17 17 :=
  section_of (p:=6622) (u:=94619) (P:=39643) coverW950k17h17 tollW950k17h17 gainW950k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
