module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1020 through 1039 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1020k20 : Mid.Policy := ⟨1020, 1039, 8, 5, 6697, 96175, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1020k20 : WorstPoint.checkGains 20 47490 1020 20 = true := by decide +kernel

private theorem partBoth1020k20_20_0 : entry policyBoth1020k20 20 20 254000 161946 2 1 = true := by decide +kernel

private theorem partBoth1020k20_20_1 : entry policyBoth1020k20 20 20 161946 119505 3 1 = true := by decide +kernel

private theorem partBoth1020k20_20_2 : entry policyBoth1020k20 20 20 119505 94239 4 1 = true := by decide +kernel

private theorem partBoth1020k20_20_3 : entry policyBoth1020k20 20 20 94239 73662 4 999 = true := by decide +kernel

private theorem partBoth1020k20_20_4 : entry policyBoth1020k20 20 20 73662 60225 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_5 : entry policyBoth1020k20 20 20 60225 51914 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_6 : entry policyBoth1020k20 20 20 51914 46393 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_7 : entry policyBoth1020k20 20 20 46393 42752 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_8 : entry policyBoth1020k20 20 20 42752 40226 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_9 : entry policyBoth1020k20 20 20 40226 38196 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_10 : entry policyBoth1020k20 20 20 38196 36867 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_11 : entry policyBoth1020k20 20 20 36867 35821 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_12 : entry policyBoth1020k20 20 20 35821 35061 5 999 = true := by decide +kernel

private theorem partBoth1020k20_20_13 : entry policyBoth1020k20 20 20 35061 33919 5 0 = true := by decide +kernel

private theorem partBoth1020k20_20_14 : entry policyBoth1020k20 20 20 33919 32161 4 0 = true := by decide +kernel

private theorem partBoth1020k20_20_15 : entry policyBoth1020k20 20 20 32161 28502 4 0 = true := by decide +kernel

private theorem partBoth1020k20_20_16 : entry policyBoth1020k20 20 20 28502 20416 4 0 = true := by decide +kernel

private theorem partBoth1020k20_20_17 : entry policyBoth1020k20 20 20 20416 6708 3 0 = true := by decide +kernel

private theorem partBoth1020k20_20_18 : entry policyBoth1020k20 20 20 6708 0 2 0 = true := by decide +kernel

theorem cBoth1020k20_20 : Covers policyBoth1020k20 20 20 :=
  ChainAt.cons partBoth1020k20_20_0 (ChainAt.cons partBoth1020k20_20_1 (ChainAt.cons partBoth1020k20_20_2 (ChainAt.cons partBoth1020k20_20_3 (ChainAt.cons partBoth1020k20_20_4 (ChainAt.cons partBoth1020k20_20_5 (ChainAt.cons partBoth1020k20_20_6 (ChainAt.cons partBoth1020k20_20_7 (ChainAt.cons partBoth1020k20_20_8 (ChainAt.cons partBoth1020k20_20_9 (ChainAt.cons partBoth1020k20_20_10 (ChainAt.cons partBoth1020k20_20_11 (ChainAt.cons partBoth1020k20_20_12 (ChainAt.cons partBoth1020k20_20_13 (ChainAt.cons partBoth1020k20_20_14 (ChainAt.cons partBoth1020k20_20_15 (ChainAt.cons partBoth1020k20_20_16 (ChainAt.cons partBoth1020k20_20_17 (ChainAt.endAt partBoth1020k20_20_18))))))))))))))))))

theorem tableBoth1020k20 : Table policyBoth1020k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1020k20_20⟩

end Conjectures.Erdos272.ShortBound.HitCheck
