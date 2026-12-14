module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k13h13 : Mid.Policy := ⟨740, 799, 8, 5, 7245, 93033, false⟩

private theorem gainW740k13h13 : WorstPoint.Gram.checkGain false 13 27679 740 60 = true := by
  decide +kernel

private theorem tollW740k13h13 : WorstPoint.hitToll policyW740k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k13h13_0 : entry false policyW740k13h13 13 13 254000 111837 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_1 : entry false policyW740k13h13 13 13 111837 76086 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_2 : entry false policyW740k13h13 13 13 76086 57966 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_3 : entry false policyW740k13h13 13 13 57966 45057 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_4 : entry false policyW740k13h13 13 13 45057 35977 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_5 : entry false policyW740k13h13 13 13 35977 29469 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_6 : entry false policyW740k13h13 13 13 29469 24847 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_7 : entry false policyW740k13h13 13 13 24847 21285 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_8 : entry false policyW740k13h13 13 13 21285 17063 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_9 : entry false policyW740k13h13 13 13 17063 12120 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_10 : entry false policyW740k13h13 13 13 12120 6017 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k13h13_11 : entry false policyW740k13h13 13 13 6017 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW740k13h13 : Covers false policyW740k13h13 13 13 :=
  ChainAt.cons partW740k13h13_0 (ChainAt.cons partW740k13h13_1 (ChainAt.cons partW740k13h13_2 (ChainAt.cons partW740k13h13_3 (ChainAt.cons partW740k13h13_4 (ChainAt.cons partW740k13h13_5 (ChainAt.cons partW740k13h13_6 (ChainAt.cons partW740k13h13_7 (ChainAt.cons partW740k13h13_8 (ChainAt.cons partW740k13h13_9 (ChainAt.cons partW740k13h13_10 (ChainAt.endAt partW740k13h13_11)))))))))))

theorem rangeW740k13h13 : Section false 740 799 13 13 :=
  section_of (p:=7245) (u:=93033) (P:=27679) coverW740k13h13 tollW740k13h13 gainW740k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
