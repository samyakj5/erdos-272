module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 32 to 50. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k32h50 : Mid.Policy := ⟨800, 849, 3, 2, 13431, 109496, false⟩

private theorem gainS800k32h50 : WorstPoint.Gram.checkGain true 32 84993 800 50 = true := by
  decide +kernel

private theorem tollS800k32h50 : WorstPoint.hitToll policyS800k32h50 51 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k32h50_0 : entry true policyS800k32h50 32 50 254000 81293 7 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k32h50_1 : entry true policyS800k32h50 32 50 81293 1376 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS800k32h50_2 : entry true policyS800k32h50 32 50 1376 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS800k32h50 : Covers true policyS800k32h50 32 50 :=
  ChainAt.cons partS800k32h50_0 (ChainAt.cons partS800k32h50_1 (ChainAt.endAt partS800k32h50_2))

theorem rangeS800k32h50 : Section true 800 849 32 50 :=
  section_of (p:=13431) (u:=109496) (P:=84993) coverS800k32h50 tollS800k32h50 gainS800k32h50
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
