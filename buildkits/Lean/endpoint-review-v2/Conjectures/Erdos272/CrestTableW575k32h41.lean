module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 32 to 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k32h41 : Mid.Policy := ⟨575, 631, 8, 5, 16844, 101716, false⟩

private theorem gainW575k32h41 : WorstPoint.Gram.checkGain false 32 44869 575 57 = true := by
  decide +kernel

private theorem tollW575k32h41 : WorstPoint.crestToll policyW575k32h41 41 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k32h41_0 : entry false policyW575k32h41 32 41 254000 93203 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k32h41_1 : entry false policyW575k32h41 32 41 93203 21652 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k32h41_2 : entry false policyW575k32h41 32 41 21652 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW575k32h41 : Covers false policyW575k32h41 32 41 :=
  ChainAt.cons partW575k32h41_0 (ChainAt.cons partW575k32h41_1 (ChainAt.endAt partW575k32h41_2))

theorem rangeW575k32h41 : Section false 575 631 32 41 :=
  section_of (p:=16844) (u:=101716) (P:=44869) coverW575k32h41 tollW575k32h41 gainW575k32h41
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
