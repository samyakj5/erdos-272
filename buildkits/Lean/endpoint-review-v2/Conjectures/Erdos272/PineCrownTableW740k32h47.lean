module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 32 to 47. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k32h47 : Mid.Policy := ⟨740, 799, 8, 5, 14099, 101665, false⟩

private theorem gainW740k32h47 : WorstPoint.Gram.checkGain false 32 55268 740 60 = true := by
  decide +kernel

private theorem tollW740k32h47 : WorstPoint.hitToll policyW740k32h47 47 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k32h47_0 : entry false policyW740k32h47 32 47 254000 96648 7 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k32h47_1 : entry false policyW740k32h47 32 47 96648 26493 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k32h47_2 : entry false policyW740k32h47 32 47 26493 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW740k32h47 : Covers false policyW740k32h47 32 47 :=
  ChainAt.cons partW740k32h47_0 (ChainAt.cons partW740k32h47_1 (ChainAt.endAt partW740k32h47_2))

theorem rangeW740k32h47 : Section false 740 799 32 47 :=
  section_of (p:=14099) (u:=101665) (P:=55268) coverW740k32h47 tollW740k32h47 gainW740k32h47
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
