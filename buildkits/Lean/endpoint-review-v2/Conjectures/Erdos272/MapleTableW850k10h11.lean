module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k10h11 : Mid.Policy := ⟨850, 899, 7, 5, 5509, 90339, false⟩

private theorem gainW850k10h11 : WorstPoint.Gram.checkGain false 10 20805 850 50 = true := by
  decide +kernel

private theorem tollW850k10h11 : WorstPoint.hitToll policyW850k10h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k10h11_0 : entry false policyW850k10h11 10 11 254000 44956 1 1 = true := by
  decide +kernel

private theorem partW850k10h11_1 : entry false policyW850k10h11 10 11 44956 19948 2 999 = true := by
  decide +kernel

private theorem partW850k10h11_2 : entry false policyW850k10h11 10 11 19948 4344 2 999 = true := by
  decide +kernel

private theorem partW850k10h11_3 : entry false policyW850k10h11 10 11 4344 0 2 999 = true := by
  decide +kernel

private theorem coverW850k10h11 : Covers false policyW850k10h11 10 11 :=
  ChainAt.cons partW850k10h11_0 (ChainAt.cons partW850k10h11_1 (ChainAt.cons partW850k10h11_2 (ChainAt.endAt partW850k10h11_3)))

theorem rangeW850k10h11 : Section false 850 899 10 11 :=
  section_of (p:=5509) (u:=90339) (P:=20805) coverW850k10h11 tollW850k10h11 gainW850k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
