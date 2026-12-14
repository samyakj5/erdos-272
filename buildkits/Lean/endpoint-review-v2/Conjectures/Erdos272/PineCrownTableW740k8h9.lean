module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k8h9 : Mid.Policy := ⟨740, 799, 8, 5, 5591, 88645, false⟩

private theorem gainW740k8h9 : WorstPoint.Gram.checkGain false 8 13654 740 60 = true := by
  decide +kernel

private theorem tollW740k8h9 : WorstPoint.hitToll policyW740k8h9 9 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k8h9_0 : entry false policyW740k8h9 8 9 254000 16761 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW740k8h9_1 : entry false policyW740k8h9 8 9 16761 4326 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k8h9_2 : entry false policyW740k8h9 8 9 4326 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverW740k8h9 : Covers false policyW740k8h9 8 9 :=
  ChainAt.cons partW740k8h9_0 (ChainAt.cons partW740k8h9_1 (ChainAt.endAt partW740k8h9_2))

theorem rangeW740k8h9 : Section false 740 799 8 9 :=
  section_of (p:=5591) (u:=88645) (P:=13654) coverW740k8h9 tollW740k8h9 gainW740k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
