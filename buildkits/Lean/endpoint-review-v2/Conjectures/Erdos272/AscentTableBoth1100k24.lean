module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1160 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k24 : Mid.Policy := ⟨1100, 1160, 7, 5, 9743, 97141, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k24 : WorstPoint.checkGains 24 56898 1100 61 = true := by decide +kernel

private theorem partBoth1100k24_24_0 : entry policyBoth1100k24 24 24 254000 153743 3 1 = true := by decide +kernel

private theorem partBoth1100k24_24_1 : entry policyBoth1100k24 24 24 153743 122653 4 1 = true := by decide +kernel

private theorem partBoth1100k24_24_2 : entry policyBoth1100k24 24 24 122653 101548 5 1 = true := by decide +kernel

private theorem partBoth1100k24_24_3 : entry policyBoth1100k24 24 24 101548 87114 5 1 = true := by decide +kernel

private theorem partBoth1100k24_24_4 : entry policyBoth1100k24 24 24 87114 80797 5 1 = true := by decide +kernel

private theorem partBoth1100k24_24_5 : entry policyBoth1100k24 24 24 80797 77023 6 1 = true := by decide +kernel

private theorem partBoth1100k24_24_6 : entry policyBoth1100k24 24 24 77023 75063 6 1 = true := by decide +kernel

private theorem partBoth1100k24_24_7 : entry policyBoth1100k24 24 24 75063 72944 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_8 : entry policyBoth1100k24 24 24 72944 70025 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_9 : entry policyBoth1100k24 24 24 70025 65923 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_10 : entry policyBoth1100k24 24 24 65923 59968 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_11 : entry policyBoth1100k24 24 24 59968 51323 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_12 : entry policyBoth1100k24 24 24 51323 38368 5 0 = true := by decide +kernel

private theorem partBoth1100k24_24_13 : entry policyBoth1100k24 24 24 38368 20698 4 0 = true := by decide +kernel

private theorem partBoth1100k24_24_14 : entry policyBoth1100k24 24 24 20698 0 3 0 = true := by decide +kernel

theorem cBoth1100k24_24 : Covers policyBoth1100k24 24 24 :=
  ChainAt.cons partBoth1100k24_24_0 (ChainAt.cons partBoth1100k24_24_1 (ChainAt.cons partBoth1100k24_24_2 (ChainAt.cons partBoth1100k24_24_3 (ChainAt.cons partBoth1100k24_24_4 (ChainAt.cons partBoth1100k24_24_5 (ChainAt.cons partBoth1100k24_24_6 (ChainAt.cons partBoth1100k24_24_7 (ChainAt.cons partBoth1100k24_24_8 (ChainAt.cons partBoth1100k24_24_9 (ChainAt.cons partBoth1100k24_24_10 (ChainAt.cons partBoth1100k24_24_11 (ChainAt.cons partBoth1100k24_24_12 (ChainAt.cons partBoth1100k24_24_13 (ChainAt.endAt partBoth1100k24_24_14))))))))))))))

theorem tableBoth1100k24 : Table policyBoth1100k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k24_24⟩

end Conjectures.Erdos272.ShortBound.Ascent
