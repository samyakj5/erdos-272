module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k24h26 : Mid.Policy := ⟨632, 689, 8, 5, 12682, 101124, false⟩

private theorem gainW632k24h26 : WorstPoint.Gram.checkGain false 24 46884 632 58 = true := by
  decide +kernel

private theorem tollW632k24h26 : WorstPoint.hitToll policyW632k24h26 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k24h26_0 : entry false policyW632k24h26 24 26 254000 171773 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_1 : entry false policyW632k24h26 24 26 171773 155085 5 1661022 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_2 : entry false policyW632k24h26 24 26 155085 138525 5 1578434 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_3 : entry false policyW632k24h26 24 26 138525 120919 5 1491958 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_4 : entry false policyW632k24h26 24 26 120919 96136 5 1394138 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_5 : entry false policyW632k24h26 24 26 96136 62648 5 1243434 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_6 : entry false policyW632k24h26 24 26 62648 23354 5 1004384 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_7 : entry false policyW632k24h26 24 26 23354 0 2 614482 0 1000000 = true := by
  decide +kernel

private theorem coverW632k24h26 : Covers false policyW632k24h26 24 26 :=
  ChainAt.cons partW632k24h26_0 (ChainAt.cons partW632k24h26_1 (ChainAt.cons partW632k24h26_2 (ChainAt.cons partW632k24h26_3 (ChainAt.cons partW632k24h26_4 (ChainAt.cons partW632k24h26_5 (ChainAt.cons partW632k24h26_6 (ChainAt.endAt partW632k24h26_7)))))))

theorem rangeW632k24h26 : Section false 632 689 24 26 :=
  section_of (p:=12682) (u:=101124) (P:=46884) coverW632k24h26 tollW632k24h26 gainW632k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
