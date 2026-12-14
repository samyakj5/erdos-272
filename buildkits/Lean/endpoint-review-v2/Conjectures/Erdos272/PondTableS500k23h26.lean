module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 23 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k23h26 : Mid.Policy := ⟨500, 574, 37, 23, 16452, 108942, false⟩

private theorem gainS500k23h26 : WorstPoint.Gram.checkGain true 23 57876 500 75 = true := by
  decide +kernel

private theorem tollS500k23h26 : WorstPoint.crestToll policyS500k23h26 27 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k23h26_0 : entry true policyS500k23h26 23 26 254000 218946 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_1 : entry true policyS500k23h26 23 26 218946 190397 5 1876668 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_2 : entry true policyS500k23h26 23 26 190397 166124 5 188707939088 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_3 : entry true policyS500k23h26 23 26 166124 136598 5 268353903686 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_4 : entry true policyS500k23h26 23 26 136598 105228 5 1483368 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_5 : entry true policyS500k23h26 23 26 105228 54826 5 1302556 0 1000000 = true := by
  decide +kernel

private theorem partS500k23h26_6 : entry true policyS500k23h26 23 26 54826 0 5 941600 0 1000000 = true := by
  decide +kernel

private theorem coverS500k23h26 : Covers true policyS500k23h26 23 26 :=
  ChainAt.cons partS500k23h26_0 (ChainAt.cons partS500k23h26_1 (ChainAt.cons partS500k23h26_2 (ChainAt.cons partS500k23h26_3 (ChainAt.cons partS500k23h26_4 (ChainAt.cons partS500k23h26_5 (ChainAt.endAt partS500k23h26_6))))))

theorem rangeS500k23h26 : Section true 500 574 23 26 :=
  section_of (N:=500) (M:=574) (k:=23) (H:=26) (p:=16452) (u:=108942) (P:=57876) coverS500k23h26 tollS500k23h26 gainS500k23h26
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
