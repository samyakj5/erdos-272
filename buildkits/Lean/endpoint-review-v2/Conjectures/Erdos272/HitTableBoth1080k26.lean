module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1080 through 1099 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1080k26 : Mid.Policy := ⟨1080, 1099, 8, 5, 7512, 98221, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1080k26 : WorstPoint.checkGains 26 58925 1080 20 = true := by decide +kernel

private theorem partBoth1080k26_26_0 : entry policyBoth1080k26 26 27 254000 163703 4 1 = true := by decide +kernel

private theorem partBoth1080k26_26_1 : entry policyBoth1080k26 26 27 163703 133977 5 1 = true := by decide +kernel

private theorem partBoth1080k26_26_2 : entry policyBoth1080k26 26 27 133977 119238 6 0 = true := by decide +kernel

private theorem partBoth1080k26_26_3 : entry policyBoth1080k26 26 27 119238 101279 5 0 = true := by decide +kernel

private theorem partBoth1080k26_26_4 : entry policyBoth1080k26 26 27 101279 77806 5 0 = true := by decide +kernel

private theorem partBoth1080k26_26_5 : entry policyBoth1080k26 26 27 77806 57439 4 0 = true := by decide +kernel

private theorem partBoth1080k26_26_6 : entry policyBoth1080k26 26 27 57439 30030 4 0 = true := by decide +kernel

private theorem partBoth1080k26_26_7 : entry policyBoth1080k26 26 27 30030 0 3 0 = true := by decide +kernel

theorem cBoth1080k26_26 : Covers policyBoth1080k26 26 27 :=
  ChainAt.cons partBoth1080k26_26_0 (ChainAt.cons partBoth1080k26_26_1 (ChainAt.cons partBoth1080k26_26_2 (ChainAt.cons partBoth1080k26_26_3 (ChainAt.cons partBoth1080k26_26_4 (ChainAt.cons partBoth1080k26_26_5 (ChainAt.cons partBoth1080k26_26_6 (ChainAt.endAt partBoth1080k26_26_7)))))))

theorem tableBoth1080k26 : Table policyBoth1080k26 26 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1080k26_26⟩

end Conjectures.Erdos272.ShortBound.HitCheck
