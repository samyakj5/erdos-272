module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k24h26 : Mid.Policy := ⟨740, 799, 8, 5, 11114, 104077, false⟩

private theorem gainS740k24h26 : WorstPoint.Gram.checkGain true 24 62975 740 60 = true := by
  decide +kernel

private theorem tollS740k24h26 : WorstPoint.hitToll policyS740k24h26 27 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k24h26_0 : entry true policyS740k24h26 24 26 254000 159558 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS740k24h26_1 : entry true policyS740k24h26 24 26 159558 133925 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partS740k24h26_2 : entry true policyS740k24h26 24 26 133925 110268 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partS740k24h26_3 : entry true policyS740k24h26 24 26 110268 78653 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS740k24h26_4 : entry true policyS740k24h26 24 26 78653 40447 5 1184808 0 1000000 = true := by
  decide +kernel

private theorem partS740k24h26_5 : entry true policyS740k24h26 24 26 40447 0 4 807258 0 1000000 = true := by
  decide +kernel

private theorem coverS740k24h26 : Covers true policyS740k24h26 24 26 :=
  ChainAt.cons partS740k24h26_0 (ChainAt.cons partS740k24h26_1 (ChainAt.cons partS740k24h26_2 (ChainAt.cons partS740k24h26_3 (ChainAt.cons partS740k24h26_4 (ChainAt.endAt partS740k24h26_5)))))

theorem rangeS740k24h26 : Section true 740 799 24 26 :=
  section_of (p:=11114) (u:=104077) (P:=62975) coverS740k24h26 tollS740k24h26 gainS740k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
