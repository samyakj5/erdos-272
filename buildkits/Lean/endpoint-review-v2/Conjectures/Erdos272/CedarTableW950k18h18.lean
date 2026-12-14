module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW950k18h18 : Mid.Policy := ⟨950, 999, 8, 5, 6777, 95193, false⟩

private theorem gainW950k18h18 : WorstPoint.Gram.checkGain false 18 41937 950 50 = true := by
  decide +kernel

private theorem tollW950k18h18 : WorstPoint.hitToll policyW950k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW950k18h18_0 : entry false policyW950k18h18 18 18 254000 125641 3 999 = true := by
  decide +kernel

private theorem partW950k18h18_1 : entry false policyW950k18h18 18 18 125641 107984 3 999 = true := by
  decide +kernel

private theorem partW950k18h18_2 : entry false policyW950k18h18 18 18 107984 70675 4 999 = true := by
  decide +kernel

private theorem partW950k18h18_3 : entry false policyW950k18h18 18 18 70675 50469 4 999 = true := by
  decide +kernel

private theorem partW950k18h18_4 : entry false policyW950k18h18 18 18 50469 38944 5 999 = true := by
  decide +kernel

private theorem partW950k18h18_5 : entry false policyW950k18h18 18 18 38944 30682 5 999 = true := by
  decide +kernel

private theorem partW950k18h18_6 : entry false policyW950k18h18 18 18 30682 24431 5 999 = true := by
  decide +kernel

private theorem partW950k18h18_7 : entry false policyW950k18h18 18 18 24431 18277 5 999 = true := by
  decide +kernel

private theorem partW950k18h18_8 : entry false policyW950k18h18 18 18 18277 7271 4 0 = true := by
  decide +kernel

private theorem partW950k18h18_9 : entry false policyW950k18h18 18 18 7271 0 2 0 = true := by
  decide +kernel

private theorem coverW950k18h18 : Covers false policyW950k18h18 18 18 :=
  ChainAt.cons partW950k18h18_0 (ChainAt.cons partW950k18h18_1 (ChainAt.cons partW950k18h18_2 (ChainAt.cons partW950k18h18_3 (ChainAt.cons partW950k18h18_4 (ChainAt.cons partW950k18h18_5 (ChainAt.cons partW950k18h18_6 (ChainAt.cons partW950k18h18_7 (ChainAt.cons partW950k18h18_8 (ChainAt.endAt partW950k18h18_9)))))))))

theorem rangeW950k18h18 : Section false 950 999 18 18 :=
  section_of (p:=6777) (u:=95193) (P:=41937) coverW950k18h18 tollW950k18h18 gainW950k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
