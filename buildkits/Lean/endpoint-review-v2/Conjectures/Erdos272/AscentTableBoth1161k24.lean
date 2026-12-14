module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1161 through 1199 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1161k24 : Mid.Policy := ⟨1161, 1199, 7, 5, 9216, 96913, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1161k24 : WorstPoint.checkGains 24 57543 1161 39 = true := by decide +kernel

private theorem partBoth1161k24_24_0 : entry policyBoth1161k24 24 24 254000 197905 2 1 = true := by decide +kernel

private theorem partBoth1161k24_24_1 : entry policyBoth1161k24 24 24 197905 140115 3 1 = true := by decide +kernel

private theorem partBoth1161k24_24_2 : entry policyBoth1161k24 24 24 140115 111257 4 1 = true := by decide +kernel

private theorem partBoth1161k24_24_3 : entry policyBoth1161k24 24 24 111257 85700 5 1 = true := by decide +kernel

private theorem partBoth1161k24_24_4 : entry policyBoth1161k24 24 24 85700 72499 5 1 = true := by decide +kernel

private theorem partBoth1161k24_24_5 : entry policyBoth1161k24 24 24 72499 66515 5 1 = true := by decide +kernel

private theorem partBoth1161k24_24_6 : entry policyBoth1161k24 24 24 66515 60463 5 0 = true := by decide +kernel

private theorem partBoth1161k24_24_7 : entry policyBoth1161k24 24 24 60463 51578 5 0 = true := by decide +kernel

private theorem partBoth1161k24_24_8 : entry policyBoth1161k24 24 24 51578 38278 5 0 = true := by decide +kernel

private theorem partBoth1161k24_24_9 : entry policyBoth1161k24 24 24 38278 20500 4 0 = true := by decide +kernel

private theorem partBoth1161k24_24_10 : entry policyBoth1161k24 24 24 20500 0 3 0 = true := by decide +kernel

theorem cBoth1161k24_24 : Covers policyBoth1161k24 24 24 :=
  ChainAt.cons partBoth1161k24_24_0 (ChainAt.cons partBoth1161k24_24_1 (ChainAt.cons partBoth1161k24_24_2 (ChainAt.cons partBoth1161k24_24_3 (ChainAt.cons partBoth1161k24_24_4 (ChainAt.cons partBoth1161k24_24_5 (ChainAt.cons partBoth1161k24_24_6 (ChainAt.cons partBoth1161k24_24_7 (ChainAt.cons partBoth1161k24_24_8 (ChainAt.cons partBoth1161k24_24_9 (ChainAt.endAt partBoth1161k24_24_10))))))))))

theorem tableBoth1161k24 : Table policyBoth1161k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1161k24_24⟩

end Conjectures.Erdos272.ShortBound.Ascent
