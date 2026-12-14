module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 23 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k23h26 : Mid.Policy := ⟨575, 631, 8, 5, 14095, 107060, false⟩

private theorem gainS575k23h26 : WorstPoint.Gram.checkGain true 23 58357 575 57 = true := by
  decide +kernel

private theorem tollS575k23h26 : WorstPoint.crestToll policyS575k23h26 27 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k23h26_0 : entry true policyS575k23h26 23 26 254000 164129 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS575k23h26_1 : entry true policyS575k23h26 23 26 164129 133344 5 314767938790 0 1000000 = true := by
  decide +kernel

private theorem partS575k23h26_2 : entry true policyS575k23h26 23 26 133344 105935 5 1464162 0 1000000 = true := by
  decide +kernel

private theorem partS575k23h26_3 : entry true policyS575k23h26 23 26 105935 65107 5 1305418 0 1000000 = true := by
  decide +kernel

private theorem partS575k23h26_4 : entry true policyS575k23h26 23 26 65107 18761 5 1024154 0 1000000 = true := by
  decide +kernel

private theorem partS575k23h26_5 : entry true policyS575k23h26 23 26 18761 0 2 551394 0 1000000 = true := by
  decide +kernel

private theorem coverS575k23h26 : Covers true policyS575k23h26 23 26 :=
  ChainAt.cons partS575k23h26_0 (ChainAt.cons partS575k23h26_1 (ChainAt.cons partS575k23h26_2 (ChainAt.cons partS575k23h26_3 (ChainAt.cons partS575k23h26_4 (ChainAt.endAt partS575k23h26_5)))))

theorem rangeS575k23h26 : Section true 575 631 23 26 :=
  section_of (p:=14095) (u:=107060) (P:=58357) coverS575k23h26 tollS575k23h26 gainS575k23h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
