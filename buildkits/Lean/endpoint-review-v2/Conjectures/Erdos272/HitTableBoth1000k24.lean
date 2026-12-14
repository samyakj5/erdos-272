module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1055 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k24 : Mid.Policy := ⟨1000, 1055, 8, 5, 7680, 97728, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k24 : WorstPoint.checkGains 24 54693 1000 56 = true := by decide +kernel

private theorem partBoth1000k24_24_0 : entry policyBoth1000k24 24 24 254000 173925 3 1 = true := by decide +kernel

private theorem partBoth1000k24_24_1 : entry policyBoth1000k24 24 24 173925 139933 4 1 = true := by decide +kernel

private theorem partBoth1000k24_24_2 : entry policyBoth1000k24 24 24 139933 125904 5 1 = true := by decide +kernel

private theorem partBoth1000k24_24_3 : entry policyBoth1000k24 24 24 125904 123772 5 1 = true := by decide +kernel

private theorem partBoth1000k24_24_4 : entry policyBoth1000k24 24 24 123772 115111 5 1 = true := by decide +kernel

private theorem partBoth1000k24_24_5 : entry policyBoth1000k24 24 24 115111 108888 5 1 = true := by decide +kernel

private theorem partBoth1000k24_24_6 : entry policyBoth1000k24 24 24 108888 96958 6 999 = true := by decide +kernel

private theorem partBoth1000k24_24_7 : entry policyBoth1000k24 24 24 96958 91178 6 999 = true := by decide +kernel

private theorem partBoth1000k24_24_8 : entry policyBoth1000k24 24 24 91178 85396 5 0 = true := by decide +kernel

private theorem partBoth1000k24_24_9 : entry policyBoth1000k24 24 24 85396 77997 5 0 = true := by decide +kernel

private theorem partBoth1000k24_24_10 : entry policyBoth1000k24 24 24 77997 68253 5 0 = true := by decide +kernel

private theorem partBoth1000k24_24_11 : entry policyBoth1000k24 24 24 68253 55055 5 0 = true := by decide +kernel

private theorem partBoth1000k24_24_12 : entry policyBoth1000k24 24 24 55055 40411 4 0 = true := by decide +kernel

private theorem partBoth1000k24_24_13 : entry policyBoth1000k24 24 24 40411 16974 4 0 = true := by decide +kernel

private theorem partBoth1000k24_24_14 : entry policyBoth1000k24 24 24 16974 0 2 0 = true := by decide +kernel

theorem cBoth1000k24_24 : Covers policyBoth1000k24 24 24 :=
  ChainAt.cons partBoth1000k24_24_0 (ChainAt.cons partBoth1000k24_24_1 (ChainAt.cons partBoth1000k24_24_2 (ChainAt.cons partBoth1000k24_24_3 (ChainAt.cons partBoth1000k24_24_4 (ChainAt.cons partBoth1000k24_24_5 (ChainAt.cons partBoth1000k24_24_6 (ChainAt.cons partBoth1000k24_24_7 (ChainAt.cons partBoth1000k24_24_8 (ChainAt.cons partBoth1000k24_24_9 (ChainAt.cons partBoth1000k24_24_10 (ChainAt.cons partBoth1000k24_24_11 (ChainAt.cons partBoth1000k24_24_12 (ChainAt.cons partBoth1000k24_24_13 (ChainAt.endAt partBoth1000k24_24_14))))))))))))))

theorem tableBoth1000k24 : Table policyBoth1000k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k24_24⟩

end Conjectures.Erdos272.ShortBound.HitCheck
