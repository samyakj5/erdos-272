module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k14h14 : Mid.Policy := ⟨740, 799, 8, 5, 7484, 93820, false⟩

private theorem gainW740k14h14 : WorstPoint.Gram.checkGain false 14 30195 740 60 = true := by
  decide +kernel

private theorem tollW740k14h14 : WorstPoint.hitToll policyW740k14h14 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k14h14_0 : entry false policyW740k14h14 14 14 254000 120362 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_1 : entry false policyW740k14h14 14 14 120362 89427 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_2 : entry false policyW740k14h14 14 14 89427 68731 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_3 : entry false policyW740k14h14 14 14 68731 48681 3 1058223 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_4 : entry false policyW740k14h14 14 14 48681 34259 3 885353 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_5 : entry false policyW740k14h14 14 14 34259 22388 4 743169 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_6 : entry false policyW740k14h14 14 14 22388 9133 4 601307 0 1000000 = true := by
  decide +kernel

private theorem partW740k14h14_7 : entry false policyW740k14h14 14 14 9133 0 4 385069 0 1000000 = true := by
  decide +kernel

private theorem coverW740k14h14 : Covers false policyW740k14h14 14 14 :=
  ChainAt.cons partW740k14h14_0 (ChainAt.cons partW740k14h14_1 (ChainAt.cons partW740k14h14_2 (ChainAt.cons partW740k14h14_3 (ChainAt.cons partW740k14h14_4 (ChainAt.cons partW740k14h14_5 (ChainAt.cons partW740k14h14_6 (ChainAt.endAt partW740k14h14_7)))))))

theorem rangeW740k14h14 : Section false 740 799 14 14 :=
  section_of (p:=7484) (u:=93820) (P:=30195) coverW740k14h14 tollW740k14h14 gainW740k14h14
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
