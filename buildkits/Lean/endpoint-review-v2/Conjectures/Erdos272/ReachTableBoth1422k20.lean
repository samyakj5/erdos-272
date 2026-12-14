module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1422 through 1499 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1422k20 : Mid.Policy := ⟨1422, 1499, 0, 0, 12682, 93871, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1422k20 : WorstPoint.checkGains 20 52397 1422 78 = true := by decide +kernel

private theorem partBoth1422k20_20_0 : entry policyBoth1422k20 20 20 254000 188127 1 1 = true := by decide +kernel

private theorem partBoth1422k20_20_1 : entry policyBoth1422k20 20 20 188127 110366 2 1 = true := by decide +kernel

private theorem partBoth1422k20_20_2 : entry policyBoth1422k20 20 20 110366 69436 3 1 = true := by decide +kernel

private theorem partBoth1422k20_20_3 : entry policyBoth1422k20 20 20 69436 54892 3 1 = true := by decide +kernel

private theorem partBoth1422k20_20_4 : entry policyBoth1422k20 20 20 54892 39629 4 1 = true := by decide +kernel

private theorem partBoth1422k20_20_5 : entry policyBoth1422k20 20 20 39629 30309 4 1 = true := by decide +kernel

private theorem partBoth1422k20_20_6 : entry policyBoth1422k20 20 20 30309 24127 4 1 = true := by decide +kernel

private theorem partBoth1422k20_20_7 : entry policyBoth1422k20 20 20 24127 18936 4 1 = true := by decide +kernel

private theorem partBoth1422k20_20_8 : entry policyBoth1422k20 20 20 18936 11130 5 1 = true := by decide +kernel

private theorem partBoth1422k20_20_9 : entry policyBoth1422k20 20 20 11130 3186 3 0 = true := by decide +kernel

private theorem partBoth1422k20_20_10 : entry policyBoth1422k20 20 20 3186 0 2 0 = true := by decide +kernel

theorem cBoth1422k20_20 : Covers policyBoth1422k20 20 20 :=
  ChainAt.cons partBoth1422k20_20_0 (ChainAt.cons partBoth1422k20_20_1 (ChainAt.cons partBoth1422k20_20_2 (ChainAt.cons partBoth1422k20_20_3 (ChainAt.cons partBoth1422k20_20_4 (ChainAt.cons partBoth1422k20_20_5 (ChainAt.cons partBoth1422k20_20_6 (ChainAt.cons partBoth1422k20_20_7 (ChainAt.cons partBoth1422k20_20_8 (ChainAt.cons partBoth1422k20_20_9 (ChainAt.endAt partBoth1422k20_20_10))))))))))

theorem tableBoth1422k20 : Table policyBoth1422k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1422k20_20⟩

end Conjectures.Erdos272.ShortBound.Reach
