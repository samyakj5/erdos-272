module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1008 through 1019 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1008k20 : Mid.Policy := ⟨1008, 1019, 8, 5, 6751, 96261, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1008k20 : WorstPoint.checkGains 20 47024 1008 12 = true := by decide +kernel

private theorem partBoth1008k20_20_0 : entry policyBoth1008k20 20 20 254000 164153 2 1 = true := by decide +kernel

private theorem partBoth1008k20_20_1 : entry policyBoth1008k20 20 20 164153 120412 3 1 = true := by decide +kernel

private theorem partBoth1008k20_20_2 : entry policyBoth1008k20 20 20 120412 96052 4 1 = true := by decide +kernel

private theorem partBoth1008k20_20_3 : entry policyBoth1008k20 20 20 96052 75278 4 999 = true := by decide +kernel

private theorem partBoth1008k20_20_4 : entry policyBoth1008k20 20 20 75278 61733 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_5 : entry policyBoth1008k20 20 20 61733 53457 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_6 : entry policyBoth1008k20 20 20 53457 48052 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_7 : entry policyBoth1008k20 20 20 48052 44407 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_8 : entry policyBoth1008k20 20 20 44407 41861 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_9 : entry policyBoth1008k20 20 20 41861 39951 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_10 : entry policyBoth1008k20 20 20 39951 38594 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_11 : entry policyBoth1008k20 20 20 38594 37697 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_12 : entry policyBoth1008k20 20 20 37697 36906 5 999 = true := by decide +kernel

private theorem partBoth1008k20_20_13 : entry policyBoth1008k20 20 20 36906 36163 5 0 = true := by decide +kernel

private theorem partBoth1008k20_20_14 : entry policyBoth1008k20 20 20 36163 34599 5 0 = true := by decide +kernel

private theorem partBoth1008k20_20_15 : entry policyBoth1008k20 20 20 34599 32063 4 0 = true := by decide +kernel

private theorem partBoth1008k20_20_16 : entry policyBoth1008k20 20 20 32063 26777 4 0 = true := by decide +kernel

private theorem partBoth1008k20_20_17 : entry policyBoth1008k20 20 20 26777 15216 4 0 = true := by decide +kernel

private theorem partBoth1008k20_20_18 : entry policyBoth1008k20 20 20 15216 0 3 0 = true := by decide +kernel

theorem cBoth1008k20_20 : Covers policyBoth1008k20 20 20 :=
  ChainAt.cons partBoth1008k20_20_0 (ChainAt.cons partBoth1008k20_20_1 (ChainAt.cons partBoth1008k20_20_2 (ChainAt.cons partBoth1008k20_20_3 (ChainAt.cons partBoth1008k20_20_4 (ChainAt.cons partBoth1008k20_20_5 (ChainAt.cons partBoth1008k20_20_6 (ChainAt.cons partBoth1008k20_20_7 (ChainAt.cons partBoth1008k20_20_8 (ChainAt.cons partBoth1008k20_20_9 (ChainAt.cons partBoth1008k20_20_10 (ChainAt.cons partBoth1008k20_20_11 (ChainAt.cons partBoth1008k20_20_12 (ChainAt.cons partBoth1008k20_20_13 (ChainAt.cons partBoth1008k20_20_14 (ChainAt.cons partBoth1008k20_20_15 (ChainAt.cons partBoth1008k20_20_16 (ChainAt.cons partBoth1008k20_20_17 (ChainAt.endAt partBoth1008k20_20_18))))))))))))))))))

theorem tableBoth1008k20 : Table policyBoth1008k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1008k20_20⟩

end Conjectures.Erdos272.ShortBound.HitCheck
