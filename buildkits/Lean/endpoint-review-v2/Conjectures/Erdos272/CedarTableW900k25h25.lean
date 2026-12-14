module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k25h25 : Mid.Policy := ⟨900, 949, 8, 5, 8804, 98897, false⟩

private theorem gainW900k25h25 : WorstPoint.Gram.checkGain false 25 54159 900 50 = true := by
  decide +kernel

private theorem tollW900k25h25 : WorstPoint.hitToll policyW900k25h25 25 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k25h25_0 : entry false policyW900k25h25 25 25 254000 155144 6 999 = true := by
  decide +kernel

private theorem partW900k25h25_1 : entry false policyW900k25h25 25 25 155144 141350 6 999 = true := by
  decide +kernel

private theorem partW900k25h25_2 : entry false policyW900k25h25 25 25 141350 135735 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_3 : entry false policyW900k25h25 25 25 135735 131223 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_4 : entry false policyW900k25h25 25 25 131223 127532 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_5 : entry false policyW900k25h25 25 25 127532 124508 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_6 : entry false policyW900k25h25 25 25 124508 114478 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_7 : entry false policyW900k25h25 25 25 114478 100570 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_8 : entry false policyW900k25h25 25 25 100570 75562 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_9 : entry false policyW900k25h25 25 25 75562 47295 6 0 = true := by
  decide +kernel

private theorem partW900k25h25_10 : entry false policyW900k25h25 25 25 47295 12334 5 0 = true := by
  decide +kernel

private theorem partW900k25h25_11 : entry false policyW900k25h25 25 25 12334 0 2 0 = true := by
  decide +kernel

private theorem coverW900k25h25 : Covers false policyW900k25h25 25 25 :=
  ChainAt.cons partW900k25h25_0 (ChainAt.cons partW900k25h25_1 (ChainAt.cons partW900k25h25_2 (ChainAt.cons partW900k25h25_3 (ChainAt.cons partW900k25h25_4 (ChainAt.cons partW900k25h25_5 (ChainAt.cons partW900k25h25_6 (ChainAt.cons partW900k25h25_7 (ChainAt.cons partW900k25h25_8 (ChainAt.cons partW900k25h25_9 (ChainAt.cons partW900k25h25_10 (ChainAt.endAt partW900k25h25_11)))))))))))

theorem rangeW900k25h25 : Section false 900 949 25 25 :=
  section_of (p:=8804) (u:=98897) (P:=54159) coverW900k25h25 tollW900k25h25 gainW900k25h25
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
