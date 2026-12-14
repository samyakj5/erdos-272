module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 36 to 53. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k36h53 : Mid.Policy := ⟨850, 899, 7, 5, 12874, 111359, false⟩

private theorem gainS850k36h53 : WorstPoint.Gram.checkGain true 36 96392 850 50 = true := by
  decide +kernel

private theorem tollS850k36h53 : WorstPoint.hitToll policyS850k36h53 54 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k36h53_0 : entry true policyS850k36h53 36 53 254000 56474 7 0 = true := by
  decide +kernel

private theorem partS850k36h53_1 : entry true policyS850k36h53 36 53 56474 0 3 0 = true := by
  decide +kernel

private theorem coverS850k36h53 : Covers true policyS850k36h53 36 53 :=
  ChainAt.cons partS850k36h53_0 (ChainAt.endAt partS850k36h53_1)

theorem rangeS850k36h53 : Section true 850 899 36 53 :=
  section_of (p:=12874) (u:=111359) (P:=96392) coverS850k36h53 tollS850k36h53 gainS850k36h53
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
