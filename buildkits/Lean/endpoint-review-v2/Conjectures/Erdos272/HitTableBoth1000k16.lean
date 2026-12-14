module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k16 : Mid.Policy := ⟨1000, 1099, 8, 5, 6123, 93436, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k16 : WorstPoint.checkGains 16 37892 1000 100 = true := by decide +kernel

private theorem partBoth1000k16_16_0 : entry policyBoth1000k16 16 16 254000 156564 1 1 = true := by decide +kernel

private theorem partBoth1000k16_16_1 : entry policyBoth1000k16 16 16 156564 109423 2 1 = true := by decide +kernel

private theorem partBoth1000k16_16_2 : entry policyBoth1000k16 16 16 109423 85562 2 999 = true := by decide +kernel

private theorem partBoth1000k16_16_3 : entry policyBoth1000k16 16 16 85562 62660 3 999 = true := by decide +kernel

private theorem partBoth1000k16_16_4 : entry policyBoth1000k16 16 16 62660 50883 3 999 = true := by decide +kernel

private theorem partBoth1000k16_16_5 : entry policyBoth1000k16 16 16 50883 43620 3 999 = true := by decide +kernel

private theorem partBoth1000k16_16_6 : entry policyBoth1000k16 16 16 43620 35020 4 999 = true := by decide +kernel

private theorem partBoth1000k16_16_7 : entry policyBoth1000k16 16 16 35020 27408 4 999 = true := by decide +kernel

private theorem partBoth1000k16_16_8 : entry policyBoth1000k16 16 16 27408 20130 4 999 = true := by decide +kernel

private theorem partBoth1000k16_16_9 : entry policyBoth1000k16 16 16 20130 12073 4 999 = true := by decide +kernel

private theorem partBoth1000k16_16_10 : entry policyBoth1000k16 16 16 12073 0 4 999 = true := by decide +kernel

theorem cBoth1000k16_16 : Covers policyBoth1000k16 16 16 :=
  ChainAt.cons partBoth1000k16_16_0 (ChainAt.cons partBoth1000k16_16_1 (ChainAt.cons partBoth1000k16_16_2 (ChainAt.cons partBoth1000k16_16_3 (ChainAt.cons partBoth1000k16_16_4 (ChainAt.cons partBoth1000k16_16_5 (ChainAt.cons partBoth1000k16_16_6 (ChainAt.cons partBoth1000k16_16_7 (ChainAt.cons partBoth1000k16_16_8 (ChainAt.cons partBoth1000k16_16_9 (ChainAt.endAt partBoth1000k16_16_10))))))))))

theorem tableBoth1000k16 : Table policyBoth1000k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k16_16⟩

end Conjectures.Erdos272.ShortBound.HitCheck
