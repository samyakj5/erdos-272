module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 36 to 59. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k36h59 : Mid.Policy := ⟨900, 999, 8, 5, 12832, 108862, false⟩

private theorem gainS900k36h59 : WorstPoint.Gram.checkGain true 36 96558 900 100 = true := by
  decide +kernel

private theorem tollS900k36h59 : WorstPoint.hitToll policyS900k36h59 60 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k36h59_0 : entry true policyS900k36h59 36 59 254000 70014 7 0 = true := by
  decide +kernel

private theorem partS900k36h59_1 : entry true policyS900k36h59 36 59 70014 0 4 0 = true := by
  decide +kernel

private theorem coverS900k36h59 : Covers true policyS900k36h59 36 59 :=
  ChainAt.cons partS900k36h59_0 (ChainAt.endAt partS900k36h59_1)

theorem rangeS900k36h59 : Section true 900 999 36 59 :=
  section_of (p:=12832) (u:=108862) (P:=96558) coverS900k36h59 tollS900k36h59 gainS900k36h59
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
