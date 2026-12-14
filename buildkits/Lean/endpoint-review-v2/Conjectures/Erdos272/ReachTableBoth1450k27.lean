module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1450 through 1499 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1450k27 : Mid.Policy := ⟨1450, 1499, 0, 0, 12438, 96429, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1450k27 : WorstPoint.checkGains 27 67735 1450 50 = true := by decide +kernel

private theorem partBoth1450k27_27_0 : entry policyBoth1450k27 27 27 254000 141001 3 1 = true := by decide +kernel

private theorem partBoth1450k27_27_1 : entry policyBoth1450k27 27 27 141001 108645 4 1 = true := by decide +kernel

private theorem partBoth1450k27_27_2 : entry policyBoth1450k27 27 27 108645 79258 5 1 = true := by decide +kernel

private theorem partBoth1450k27_27_3 : entry policyBoth1450k27 27 27 79258 62480 6 1 = true := by decide +kernel

private theorem partBoth1450k27_27_4 : entry policyBoth1450k27 27 27 62480 50282 5 0 = true := by decide +kernel

private theorem partBoth1450k27_27_5 : entry policyBoth1450k27 27 27 50282 32841 5 0 = true := by decide +kernel

private theorem partBoth1450k27_27_6 : entry policyBoth1450k27 27 27 32841 10368 4 0 = true := by decide +kernel

private theorem partBoth1450k27_27_7 : entry policyBoth1450k27 27 27 10368 0 2 0 = true := by decide +kernel

theorem cBoth1450k27_27 : Covers policyBoth1450k27 27 27 :=
  ChainAt.cons partBoth1450k27_27_0 (ChainAt.cons partBoth1450k27_27_1 (ChainAt.cons partBoth1450k27_27_2 (ChainAt.cons partBoth1450k27_27_3 (ChainAt.cons partBoth1450k27_27_4 (ChainAt.cons partBoth1450k27_27_5 (ChainAt.cons partBoth1450k27_27_6 (ChainAt.endAt partBoth1450k27_27_7)))))))

theorem tableBoth1450k27 : Table policyBoth1450k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1450k27_27⟩

end Conjectures.Erdos272.ShortBound.Reach
