module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 26 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k26h28 : Mid.Policy := ⟨850, 899, 7, 5, 9694, 99864, false⟩

private theorem gainW850k26h28 : WorstPoint.Gram.checkGain false 26 55058 850 50 = true := by
  decide +kernel

private theorem tollW850k26h28 : WorstPoint.hitToll policyW850k26h28 28 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k26h28_0 : entry false policyW850k26h28 26 28 254000 151882 7 0 = true := by
  decide +kernel

private theorem partW850k26h28_1 : entry false policyW850k26h28 26 28 151882 122241 6 0 = true := by
  decide +kernel

private theorem partW850k26h28_2 : entry false policyW850k26h28 26 28 122241 89973 6 0 = true := by
  decide +kernel

private theorem partW850k26h28_3 : entry false policyW850k26h28 26 28 89973 53940 6 0 = true := by
  decide +kernel

private theorem partW850k26h28_4 : entry false policyW850k26h28 26 28 53940 13729 5 0 = true := by
  decide +kernel

private theorem partW850k26h28_5 : entry false policyW850k26h28 26 28 13729 0 2 0 = true := by
  decide +kernel

private theorem coverW850k26h28 : Covers false policyW850k26h28 26 28 :=
  ChainAt.cons partW850k26h28_0 (ChainAt.cons partW850k26h28_1 (ChainAt.cons partW850k26h28_2 (ChainAt.cons partW850k26h28_3 (ChainAt.cons partW850k26h28_4 (ChainAt.endAt partW850k26h28_5)))))

theorem rangeW850k26h28 : Section false 850 899 26 28 :=
  section_of (p:=9694) (u:=99864) (P:=55058) coverW850k26h28 tollW850k26h28 gainW850k26h28
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
