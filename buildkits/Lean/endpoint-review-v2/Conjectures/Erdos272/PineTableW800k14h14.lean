module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k14h14 : Mid.Policy := ⟨800, 849, 3, 2, 6876, 93487, false⟩

private theorem gainW800k14h14 : WorstPoint.Gram.checkGain false 14 30627 800 50 = true := by
  decide +kernel

private theorem tollW800k14h14 : WorstPoint.hitToll policyW800k14h14 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k14h14_0 : entry false policyW800k14h14 14 14 254000 108204 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_1 : entry false policyW800k14h14 14 14 108204 71520 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_2 : entry false policyW800k14h14 14 14 71520 49219 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_3 : entry false policyW800k14h14 14 14 49219 35182 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_4 : entry false policyW800k14h14 14 14 35182 26925 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_5 : entry false policyW800k14h14 14 14 26925 19916 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_6 : entry false policyW800k14h14 14 14 19916 10476 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k14h14_7 : entry false policyW800k14h14 14 14 10476 0 4 1999 0 1000000 = true := by
  decide +kernel

private theorem coverW800k14h14 : Covers false policyW800k14h14 14 14 :=
  ChainAt.cons partW800k14h14_0 (ChainAt.cons partW800k14h14_1 (ChainAt.cons partW800k14h14_2 (ChainAt.cons partW800k14h14_3 (ChainAt.cons partW800k14h14_4 (ChainAt.cons partW800k14h14_5 (ChainAt.cons partW800k14h14_6 (ChainAt.endAt partW800k14h14_7)))))))

theorem rangeW800k14h14 : Section false 800 849 14 14 :=
  section_of (p:=6876) (u:=93487) (P:=30627) coverW800k14h14 tollW800k14h14 gainW800k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
