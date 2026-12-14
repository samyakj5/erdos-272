module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k12h13 : Mid.Policy := ⟨900, 999, 8, 5, 6237, 92278, false⟩

private theorem gainS900k12h13 : WorstPoint.Gram.checkGain true 12 30289 900 100 = true := by
  decide +kernel

private theorem tollS900k12h13 : WorstPoint.hitToll policyS900k12h13 14 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k12h13_0 : entry true policyS900k12h13 12 13 254000 89945 1 1 = true := by
  decide +kernel

private theorem partS900k12h13_1 : entry true policyS900k12h13 12 13 89945 53614 2 999 = true := by
  decide +kernel

private theorem partS900k12h13_2 : entry true policyS900k12h13 12 13 53614 33176 3 999 = true := by
  decide +kernel

private theorem partS900k12h13_3 : entry true policyS900k12h13 12 13 33176 19053 3 999 = true := by
  decide +kernel

private theorem partS900k12h13_4 : entry true policyS900k12h13 12 13 19053 5972 3 999 = true := by
  decide +kernel

private theorem partS900k12h13_5 : entry true policyS900k12h13 12 13 5972 0 3 999 = true := by
  decide +kernel

private theorem coverS900k12h13 : Covers true policyS900k12h13 12 13 :=
  ChainAt.cons partS900k12h13_0 (ChainAt.cons partS900k12h13_1 (ChainAt.cons partS900k12h13_2 (ChainAt.cons partS900k12h13_3 (ChainAt.cons partS900k12h13_4 (ChainAt.endAt partS900k12h13_5)))))

theorem rangeS900k12h13 : Section true 900 999 12 13 :=
  section_of (p:=6237) (u:=92278) (P:=30289) coverS900k12h13 tollS900k12h13 gainS900k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
