module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k8h9 : Mid.Policy := ⟨850, 899, 7, 5, 4818, 88681, false⟩

private theorem gainW850k8h9 : WorstPoint.Gram.checkGain false 8 14844 850 50 = true := by
  decide +kernel

private theorem tollW850k8h9 : WorstPoint.hitToll policyW850k8h9 9 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k8h9_0 : entry false policyW850k8h9 8 9 254000 731 1 1 = true := by
  decide +kernel

private theorem partW850k8h9_1 : entry false policyW850k8h9 8 9 731 0 2 999 = true := by
  decide +kernel

private theorem coverW850k8h9 : Covers false policyW850k8h9 8 9 :=
  ChainAt.cons partW850k8h9_0 (ChainAt.endAt partW850k8h9_1)

theorem rangeW850k8h9 : Section false 850 899 8 9 :=
  section_of (p:=4818) (u:=88681) (P:=14844) coverW850k8h9 tollW850k8h9 gainW850k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
