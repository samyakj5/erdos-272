module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k12h12 : Mid.Policy := ⟨800, 849, 3, 2, 6121, 91945, false⟩

private theorem gainW800k12h12 : WorstPoint.Gram.checkGain false 12 25391 800 50 = true := by
  decide +kernel

private theorem tollW800k12h12 : WorstPoint.hitToll policyW800k12h12 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k12h12_0 : entry false policyW800k12h12 12 12 254000 81805 1 1 0 1000000 = true := by
  decide +kernel

private theorem partW800k12h12_1 : entry false policyW800k12h12 12 12 81805 44005 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k12h12_2 : entry false policyW800k12h12 12 12 44005 25339 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k12h12_3 : entry false policyW800k12h12 12 12 25339 10551 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k12h12_4 : entry false policyW800k12h12 12 12 10551 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW800k12h12 : Covers false policyW800k12h12 12 12 :=
  ChainAt.cons partW800k12h12_0 (ChainAt.cons partW800k12h12_1 (ChainAt.cons partW800k12h12_2 (ChainAt.cons partW800k12h12_3 (ChainAt.endAt partW800k12h12_4))))

theorem rangeW800k12h12 : Section false 800 849 12 12 :=
  section_of (p:=6121) (u:=91945) (P:=25391) coverW800k12h12 tollW800k12h12 gainW800k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
