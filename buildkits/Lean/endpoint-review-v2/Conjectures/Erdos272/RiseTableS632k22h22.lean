module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k22h22 : Mid.Policy := ⟨632, 689, 8, 5, 12016, 104634, false⟩

private theorem gainS632k22h22 : WorstPoint.Gram.checkGain true 22 56558 632 58 = true := by
  decide +kernel

private theorem tollS632k22h22 : WorstPoint.hitToll policyS632k22h22 23 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k22h22_0 : entry true policyS632k22h22 22 22 254000 181753 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_1 : entry true policyS632k22h22 22 22 181753 174858 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_2 : entry true policyS632k22h22 22 22 174858 167524 5 1675842 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_3 : entry true policyS632k22h22 22 22 167524 160406 5 1640388 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_4 : entry true policyS632k22h22 22 22 160406 152746 5 1605230 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_5 : entry true policyS632k22h22 22 22 152746 144339 5 1566510 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_6 : entry true policyS632k22h22 22 22 144339 134989 5 1522880 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_7 : entry true policyS632k22h22 22 22 134989 124513 5 1472834 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_8 : entry true policyS632k22h22 22 22 124513 107712 5 1414656 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_9 : entry true policyS632k22h22 22 22 107712 81139 5 1315982 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_10 : entry true policyS632k22h22 22 22 81139 49332 5 1142598 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_11 : entry true policyS632k22h22 22 22 49332 8154 5 891634 0 1000000 = true := by
  decide +kernel

private theorem partS632k22h22_12 : entry true policyS632k22h22 22 22 8154 0 2 364400 0 1000000 = true := by
  decide +kernel

private theorem coverS632k22h22 : Covers true policyS632k22h22 22 22 :=
  ChainAt.cons partS632k22h22_0 (ChainAt.cons partS632k22h22_1 (ChainAt.cons partS632k22h22_2 (ChainAt.cons partS632k22h22_3 (ChainAt.cons partS632k22h22_4 (ChainAt.cons partS632k22h22_5 (ChainAt.cons partS632k22h22_6 (ChainAt.cons partS632k22h22_7 (ChainAt.cons partS632k22h22_8 (ChainAt.cons partS632k22h22_9 (ChainAt.cons partS632k22h22_10 (ChainAt.cons partS632k22h22_11 (ChainAt.endAt partS632k22h22_12))))))))))))

theorem rangeS632k22h22 : Section true 632 689 22 22 :=
  section_of (p:=12016) (u:=104634) (P:=56558) coverS632k22h22 tollS632k22h22 gainS632k22h22
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
