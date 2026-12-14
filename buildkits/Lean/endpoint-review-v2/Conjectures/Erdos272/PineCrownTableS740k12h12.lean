module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k12h12 : Mid.Policy := ⟨740, 799, 8, 5, 7245, 93506, false⟩

private theorem gainS740k12h12 : WorstPoint.Gram.checkGain true 12 29190 740 60 = true := by
  decide +kernel

private theorem tollS740k12h12 : WorstPoint.hitToll policyS740k12h12 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k12h12_0 : entry true policyS740k12h12 12 12 254000 95684 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS740k12h12_1 : entry true policyS740k12h12 12 12 95684 58343 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k12h12_2 : entry true policyS740k12h12 12 12 58343 38143 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k12h12_3 : entry true policyS740k12h12 12 12 38143 23744 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k12h12_4 : entry true policyS740k12h12 12 12 23744 12366 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS740k12h12_5 : entry true policyS740k12h12 12 12 12366 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverS740k12h12 : Covers true policyS740k12h12 12 12 :=
  ChainAt.cons partS740k12h12_0 (ChainAt.cons partS740k12h12_1 (ChainAt.cons partS740k12h12_2 (ChainAt.cons partS740k12h12_3 (ChainAt.cons partS740k12h12_4 (ChainAt.endAt partS740k12h12_5)))))

theorem rangeS740k12h12 : Section true 740 799 12 12 :=
  section_of (p:=7245) (u:=93506) (P:=29190) coverS740k12h12 tollS740k12h12 gainS740k12h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
