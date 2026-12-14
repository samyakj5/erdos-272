module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1080 through 1099 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1080k20 : Mid.Policy := ⟨1080, 1099, 8, 5, 6328, 95637, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1080k20 : WorstPoint.checkGains 20 47565 1080 20 = true := by decide +kernel

private theorem partBoth1080k20_20_0 : entry policyBoth1080k20 20 20 254000 151781 2 1 = true := by decide +kernel

private theorem partBoth1080k20_20_1 : entry policyBoth1080k20 20 20 151781 111133 3 1 = true := by decide +kernel

private theorem partBoth1080k20_20_2 : entry policyBoth1080k20 20 20 111133 83063 4 1 = true := by decide +kernel

private theorem partBoth1080k20_20_3 : entry policyBoth1080k20 20 20 83063 62807 4 999 = true := by decide +kernel

private theorem partBoth1080k20_20_4 : entry policyBoth1080k20 20 20 62807 48342 5 999 = true := by decide +kernel

private theorem partBoth1080k20_20_5 : entry policyBoth1080k20 20 20 48342 38870 5 999 = true := by decide +kernel

private theorem partBoth1080k20_20_6 : entry policyBoth1080k20 20 20 38870 32101 5 999 = true := by decide +kernel

private theorem partBoth1080k20_20_7 : entry policyBoth1080k20 20 20 32101 27040 5 999 = true := by decide +kernel

private theorem partBoth1080k20_20_8 : entry policyBoth1080k20 20 20 27040 19000 4 0 = true := by decide +kernel

private theorem partBoth1080k20_20_9 : entry policyBoth1080k20 20 20 19000 4872 3 0 = true := by decide +kernel

private theorem partBoth1080k20_20_10 : entry policyBoth1080k20 20 20 4872 1257 1 1 = true := by decide +kernel

private theorem partBoth1080k20_20_11 : entry policyBoth1080k20 20 20 1257 0 1 1 = true := by decide +kernel

theorem cBoth1080k20_20 : Covers policyBoth1080k20 20 20 :=
  ChainAt.cons partBoth1080k20_20_0 (ChainAt.cons partBoth1080k20_20_1 (ChainAt.cons partBoth1080k20_20_2 (ChainAt.cons partBoth1080k20_20_3 (ChainAt.cons partBoth1080k20_20_4 (ChainAt.cons partBoth1080k20_20_5 (ChainAt.cons partBoth1080k20_20_6 (ChainAt.cons partBoth1080k20_20_7 (ChainAt.cons partBoth1080k20_20_8 (ChainAt.cons partBoth1080k20_20_9 (ChainAt.cons partBoth1080k20_20_10 (ChainAt.endAt partBoth1080k20_20_11)))))))))))

theorem tableBoth1080k20 : Table policyBoth1080k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1080k20_20⟩

end Conjectures.Erdos272.ShortBound.HitCheck
