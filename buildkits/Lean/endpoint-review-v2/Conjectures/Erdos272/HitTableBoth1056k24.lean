module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1056 through 1099 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1056k24 : Mid.Policy := ⟨1056, 1099, 8, 5, 7245, 97445, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1056k24 : WorstPoint.checkGains 24 55516 1056 44 = true := by decide +kernel

private theorem partBoth1056k24_24_0 : entry policyBoth1056k24 24 24 254000 163873 3 1 = true := by decide +kernel

private theorem partBoth1056k24_24_1 : entry policyBoth1056k24 24 24 163873 129305 4 1 = true := by decide +kernel

private theorem partBoth1056k24_24_2 : entry policyBoth1056k24 24 24 129305 115436 5 1 = true := by decide +kernel

private theorem partBoth1056k24_24_3 : entry policyBoth1056k24 24 24 115436 100837 5 1 = true := by decide +kernel

private theorem partBoth1056k24_24_4 : entry policyBoth1056k24 24 24 100837 88357 5 999 = true := by decide +kernel

private theorem partBoth1056k24_24_5 : entry policyBoth1056k24 24 24 88357 79153 6 999 = true := by decide +kernel

private theorem partBoth1056k24_24_6 : entry policyBoth1056k24 24 24 79153 70467 5 0 = true := by decide +kernel

private theorem partBoth1056k24_24_7 : entry policyBoth1056k24 24 24 70467 58593 5 0 = true := by decide +kernel

private theorem partBoth1056k24_24_8 : entry policyBoth1056k24 24 24 58593 41990 5 0 = true := by decide +kernel

private theorem partBoth1056k24_24_9 : entry policyBoth1056k24 24 24 41990 20381 4 0 = true := by decide +kernel

private theorem partBoth1056k24_24_10 : entry policyBoth1056k24 24 24 20381 6446 2 0 = true := by decide +kernel

private theorem partBoth1056k24_24_11 : entry policyBoth1056k24 24 24 6446 0 1 1 = true := by decide +kernel

theorem cBoth1056k24_24 : Covers policyBoth1056k24 24 24 :=
  ChainAt.cons partBoth1056k24_24_0 (ChainAt.cons partBoth1056k24_24_1 (ChainAt.cons partBoth1056k24_24_2 (ChainAt.cons partBoth1056k24_24_3 (ChainAt.cons partBoth1056k24_24_4 (ChainAt.cons partBoth1056k24_24_5 (ChainAt.cons partBoth1056k24_24_6 (ChainAt.cons partBoth1056k24_24_7 (ChainAt.cons partBoth1056k24_24_8 (ChainAt.cons partBoth1056k24_24_9 (ChainAt.cons partBoth1056k24_24_10 (ChainAt.endAt partBoth1056k24_24_11)))))))))))

theorem tableBoth1056k24 : Table policyBoth1056k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1056k24_24⟩

end Conjectures.Erdos272.ShortBound.HitCheck
