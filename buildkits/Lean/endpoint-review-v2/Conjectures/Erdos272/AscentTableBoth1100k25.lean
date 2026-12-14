module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1189 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k25 : Mid.Policy := ⟨1100, 1189, 7, 5, 10071, 97243, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k25 : WorstPoint.checkGains 25 58675 1100 90 = true := by decide +kernel

private theorem partBoth1100k25_25_0 : entry policyBoth1100k25 25 25 254000 165200 3 1 = true := by decide +kernel

private theorem partBoth1100k25_25_1 : entry policyBoth1100k25 25 25 165200 133030 4 1 = true := by decide +kernel

private theorem partBoth1100k25_25_2 : entry policyBoth1100k25 25 25 133030 118203 5 1 = true := by decide +kernel

private theorem partBoth1100k25_25_3 : entry policyBoth1100k25 25 25 118203 104651 5 1 = true := by decide +kernel

private theorem partBoth1100k25_25_4 : entry policyBoth1100k25 25 25 104651 94987 5 1 = true := by decide +kernel

private theorem partBoth1100k25_25_5 : entry policyBoth1100k25 25 25 94987 88448 6 1 = true := by decide +kernel

private theorem partBoth1100k25_25_6 : entry policyBoth1100k25 25 25 88448 84475 5 0 = true := by decide +kernel

private theorem partBoth1100k25_25_7 : entry policyBoth1100k25 25 25 84475 79380 5 0 = true := by decide +kernel

private theorem partBoth1100k25_25_8 : entry policyBoth1100k25 25 25 79380 72752 5 0 = true := by decide +kernel

private theorem partBoth1100k25_25_9 : entry policyBoth1100k25 25 25 72752 63848 5 0 = true := by decide +kernel

private theorem partBoth1100k25_25_10 : entry policyBoth1100k25 25 25 63848 51668 5 0 = true := by decide +kernel

private theorem partBoth1100k25_25_11 : entry policyBoth1100k25 25 25 51668 38390 4 0 = true := by decide +kernel

private theorem partBoth1100k25_25_12 : entry policyBoth1100k25 25 25 38390 16691 4 0 = true := by decide +kernel

private theorem partBoth1100k25_25_13 : entry policyBoth1100k25 25 25 16691 0 2 0 = true := by decide +kernel

theorem cBoth1100k25_25 : Covers policyBoth1100k25 25 25 :=
  ChainAt.cons partBoth1100k25_25_0 (ChainAt.cons partBoth1100k25_25_1 (ChainAt.cons partBoth1100k25_25_2 (ChainAt.cons partBoth1100k25_25_3 (ChainAt.cons partBoth1100k25_25_4 (ChainAt.cons partBoth1100k25_25_5 (ChainAt.cons partBoth1100k25_25_6 (ChainAt.cons partBoth1100k25_25_7 (ChainAt.cons partBoth1100k25_25_8 (ChainAt.cons partBoth1100k25_25_9 (ChainAt.cons partBoth1100k25_25_10 (ChainAt.cons partBoth1100k25_25_11 (ChainAt.cons partBoth1100k25_25_12 (ChainAt.endAt partBoth1100k25_25_13)))))))))))))

theorem tableBoth1100k25 : Table policyBoth1100k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k25_25⟩

end Conjectures.Erdos272.ShortBound.Ascent
