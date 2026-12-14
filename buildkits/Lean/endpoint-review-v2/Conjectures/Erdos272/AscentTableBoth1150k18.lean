module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1150 through 1199 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1150k18 : Mid.Policy := ⟨1150, 1199, 7, 5, 8506, 94192, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1150k18 : WorstPoint.checkGains 18 44491 1150 50 = true := by decide +kernel

private theorem partBoth1150k18_18_0 : entry policyBoth1150k18 18 18 254000 178852 1 1 = true := by decide +kernel

private theorem partBoth1150k18_18_1 : entry policyBoth1150k18 18 18 178852 107593 2 1 = true := by decide +kernel

private theorem partBoth1150k18_18_2 : entry policyBoth1150k18 18 18 107593 87978 2 1 = true := by decide +kernel

private theorem partBoth1150k18_18_3 : entry policyBoth1150k18 18 18 87978 61205 3 1 = true := by decide +kernel

private theorem partBoth1150k18_18_4 : entry policyBoth1150k18 18 18 61205 49805 3 1 = true := by decide +kernel

private theorem partBoth1150k18_18_5 : entry policyBoth1150k18 18 18 49805 38370 4 1 = true := by decide +kernel

private theorem partBoth1150k18_18_6 : entry policyBoth1150k18 18 18 38370 30329 4 1 = true := by decide +kernel

private theorem partBoth1150k18_18_7 : entry policyBoth1150k18 18 18 30329 24758 4 1 = true := by decide +kernel

private theorem partBoth1150k18_18_8 : entry policyBoth1150k18 18 18 24758 19752 4 1 = true := by decide +kernel

private theorem partBoth1150k18_18_9 : entry policyBoth1150k18 18 18 19752 14933 4 1 = true := by decide +kernel

private theorem partBoth1150k18_18_10 : entry policyBoth1150k18 18 18 14933 9681 4 0 = true := by decide +kernel

private theorem partBoth1150k18_18_11 : entry policyBoth1150k18 18 18 9681 0 3 0 = true := by decide +kernel

theorem cBoth1150k18_18 : Covers policyBoth1150k18 18 18 :=
  ChainAt.cons partBoth1150k18_18_0 (ChainAt.cons partBoth1150k18_18_1 (ChainAt.cons partBoth1150k18_18_2 (ChainAt.cons partBoth1150k18_18_3 (ChainAt.cons partBoth1150k18_18_4 (ChainAt.cons partBoth1150k18_18_5 (ChainAt.cons partBoth1150k18_18_6 (ChainAt.cons partBoth1150k18_18_7 (ChainAt.cons partBoth1150k18_18_8 (ChainAt.cons partBoth1150k18_18_9 (ChainAt.cons partBoth1150k18_18_10 (ChainAt.endAt partBoth1150k18_18_11)))))))))))

theorem tableBoth1150k18 : Table policyBoth1150k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1150k18_18⟩

end Conjectures.Erdos272.ShortBound.Ascent
