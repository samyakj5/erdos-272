module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k15h15 : Mid.Policy := ⟨800, 849, 3, 2, 7342, 94218, false⟩

private theorem gainW800k15h15 : WorstPoint.Gram.checkGain false 15 33110 800 50 = true := by
  decide +kernel

private theorem tollW800k15h15 : WorstPoint.hitToll policyW800k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k15h15_0 : entry false policyW800k15h15 15 15 254000 118244 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_1 : entry false policyW800k15h15 15 15 118244 82202 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_2 : entry false policyW800k15h15 15 15 82202 60067 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_3 : entry false policyW800k15h15 15 15 60067 47439 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_4 : entry false policyW800k15h15 15 15 47439 37952 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_5 : entry false policyW800k15h15 15 15 37952 30471 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_6 : entry false policyW800k15h15 15 15 30471 24453 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_7 : entry false policyW800k15h15 15 15 24453 19590 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_8 : entry false policyW800k15h15 15 15 19590 13661 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_9 : entry false policyW800k15h15 15 15 13661 5186 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k15h15_10 : entry false policyW800k15h15 15 15 5186 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverW800k15h15 : Covers false policyW800k15h15 15 15 :=
  ChainAt.cons partW800k15h15_0 (ChainAt.cons partW800k15h15_1 (ChainAt.cons partW800k15h15_2 (ChainAt.cons partW800k15h15_3 (ChainAt.cons partW800k15h15_4 (ChainAt.cons partW800k15h15_5 (ChainAt.cons partW800k15h15_6 (ChainAt.cons partW800k15h15_7 (ChainAt.cons partW800k15h15_8 (ChainAt.cons partW800k15h15_9 (ChainAt.endAt partW800k15h15_10))))))))))

theorem rangeW800k15h15 : Section false 800 849 15 15 :=
  section_of (p:=7342) (u:=94218) (P:=33110) coverW800k15h15 tollW800k15h15 gainW800k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
