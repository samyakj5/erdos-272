module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 32 to 47. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k32h47 : Mid.Policy := ⟨740, 799, 8, 5, 14174, 110750, false⟩

private theorem gainS740k32h47 : WorstPoint.Gram.checkGain true 32 84302 740 60 = true := by
  decide +kernel

private theorem tollS740k32h47 : WorstPoint.hitToll policyS740k32h47 48 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k32h47_0 : entry true policyS740k32h47 32 47 254000 80785 7 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k32h47_1 : entry true policyS740k32h47 32 47 80785 285 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k32h47_2 : entry true policyS740k32h47 32 47 285 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS740k32h47 : Covers true policyS740k32h47 32 47 :=
  ChainAt.cons partS740k32h47_0 (ChainAt.cons partS740k32h47_1 (ChainAt.endAt partS740k32h47_2))

theorem rangeS740k32h47 : Section true 740 799 32 47 :=
  section_of (p:=14174) (u:=110750) (P:=84302) coverS740k32h47 tollS740k32h47 gainS740k32h47
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
