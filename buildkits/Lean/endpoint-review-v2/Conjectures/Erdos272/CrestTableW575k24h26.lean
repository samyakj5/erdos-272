module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k24h26 : Mid.Policy := ⟨575, 631, 8, 5, 13749, 101501, false⟩

private theorem gainW575k24h26 : WorstPoint.Gram.checkGain false 24 44326 575 57 = true := by
  decide +kernel

private theorem tollW575k24h26 : WorstPoint.crestToll policyW575k24h26 26 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k24h26_0 : entry false policyW575k24h26 24 26 254000 169177 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_1 : entry false policyW575k24h26 24 26 169177 142567 5 303507952262 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_2 : entry false policyW575k24h26 24 26 142567 119884 5 395377909208 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_3 : entry false policyW575k24h26 24 26 119884 90670 5 1388482 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_4 : entry false policyW575k24h26 24 26 90670 53481 5 1207970 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_5 : entry false policyW575k24h26 24 26 53481 9605 5 928550 0 1000000 = true := by
  decide +kernel

private theorem partW575k24h26_6 : entry false policyW575k24h26 24 26 9605 0 2 395532 0 1000000 = true := by
  decide +kernel

private theorem coverW575k24h26 : Covers false policyW575k24h26 24 26 :=
  ChainAt.cons partW575k24h26_0 (ChainAt.cons partW575k24h26_1 (ChainAt.cons partW575k24h26_2 (ChainAt.cons partW575k24h26_3 (ChainAt.cons partW575k24h26_4 (ChainAt.cons partW575k24h26_5 (ChainAt.endAt partW575k24h26_6))))))

theorem rangeW575k24h26 : Section false 575 631 24 26 :=
  section_of (p:=13749) (u:=101501) (P:=44326) coverW575k24h26 tollW575k24h26 gainW575k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
