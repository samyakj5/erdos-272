module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 36 to 53. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k36h53 : Mid.Policy := ⟨850, 899, 7, 5, 12817, 101345, false⟩

private theorem gainW850k36h53 : WorstPoint.Gram.checkGain false 36 60383 850 50 = true := by
  decide +kernel

private theorem tollW850k36h53 : WorstPoint.hitToll policyW850k36h53 53 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k36h53_0 : entry false policyW850k36h53 36 53 254000 72199 7 0 = true := by
  decide +kernel

private theorem partW850k36h53_1 : entry false policyW850k36h53 36 53 72199 0 4 0 = true := by
  decide +kernel

private theorem coverW850k36h53 : Covers false policyW850k36h53 36 53 :=
  ChainAt.cons partW850k36h53_0 (ChainAt.endAt partW850k36h53_1)

theorem rangeW850k36h53 : Section false 850 899 36 53 :=
  section_of (p:=12817) (u:=101345) (P:=60383) coverW850k36h53 tollW850k36h53 gainW850k36h53
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
