module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k10h11 : Mid.Policy := ⟨740, 799, 8, 5, 6666, 91642, false⟩

private theorem gainS740k10h11 : WorstPoint.Gram.checkGain true 10 23235 740 60 = true := by
  decide +kernel

private theorem tollS740k10h11 : WorstPoint.hitToll policyS740k10h11 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k10h11_0 : entry true policyS740k10h11 10 11 254000 66467 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_1 : entry true policyS740k10h11 10 11 66467 41836 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_2 : entry true policyS740k10h11 10 11 41836 28614 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_3 : entry true policyS740k10h11 10 11 28614 21296 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_4 : entry true policyS740k10h11 10 11 21296 13396 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_5 : entry true policyS740k10h11 10 11 13396 868 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k10h11_6 : entry true policyS740k10h11 10 11 868 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS740k10h11 : Covers true policyS740k10h11 10 11 :=
  ChainAt.cons partS740k10h11_0 (ChainAt.cons partS740k10h11_1 (ChainAt.cons partS740k10h11_2 (ChainAt.cons partS740k10h11_3 (ChainAt.cons partS740k10h11_4 (ChainAt.cons partS740k10h11_5 (ChainAt.endAt partS740k10h11_6))))))

theorem rangeS740k10h11 : Section true 740 799 10 11 :=
  section_of (p:=6666) (u:=91642) (P:=23235) coverS740k10h11 tollS740k10h11 gainS740k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
