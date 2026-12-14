module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k26 : Mid.Policy := ⟨850, 899, 7, 5, 9385, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k26_26_0 : entry policyOak850k26 26 26 254000 155298 2 1 = true := by decide +kernel

private theorem partOak850k26_26_1 : entry policyOak850k26 26 26 155298 119824 3 1 = true := by decide +kernel

private theorem partOak850k26_26_2 : entry policyOak850k26 26 26 119824 95557 4 1 = true := by decide +kernel

private theorem partOak850k26_26_3 : entry policyOak850k26 26 26 95557 76736 4 998 = true := by decide +kernel

private theorem partOak850k26_26_4 : entry policyOak850k26 26 26 76736 63757 5 998 = true := by decide +kernel

private theorem partOak850k26_26_5 : entry policyOak850k26 26 26 63757 58567 5 998 = true := by decide +kernel

private theorem partOak850k26_26_6 : entry policyOak850k26 26 26 58567 55290 5 0 = true := by decide +kernel

private theorem partOak850k26_26_7 : entry policyOak850k26 26 26 55290 51460 5 0 = true := by decide +kernel

private theorem partOak850k26_26_8 : entry policyOak850k26 26 26 51460 46649 5 0 = true := by decide +kernel

private theorem partOak850k26_26_9 : entry policyOak850k26 26 26 46649 40693 5 0 = true := by decide +kernel

private theorem partOak850k26_26_10 : entry policyOak850k26 26 26 40693 33152 5 0 = true := by decide +kernel

private theorem partOak850k26_26_11 : entry policyOak850k26 26 26 33152 24289 4 0 = true := by decide +kernel

private theorem partOak850k26_26_12 : entry policyOak850k26 26 26 24289 10254 4 0 = true := by decide +kernel

private theorem partOak850k26_26_13 : entry policyOak850k26 26 26 10254 0 2 0 = true := by decide +kernel

theorem cOak850k26_26 : Covers policyOak850k26 26 26 :=
  ChainAt.cons partOak850k26_26_0 (ChainAt.cons partOak850k26_26_1 (ChainAt.cons partOak850k26_26_2 (ChainAt.cons partOak850k26_26_3 (ChainAt.cons partOak850k26_26_4 (ChainAt.cons partOak850k26_26_5 (ChainAt.cons partOak850k26_26_6 (ChainAt.cons partOak850k26_26_7 (ChainAt.cons partOak850k26_26_8 (ChainAt.cons partOak850k26_26_9 (ChainAt.cons partOak850k26_26_10 (ChainAt.cons partOak850k26_26_11 (ChainAt.cons partOak850k26_26_12 (ChainAt.endAt partOak850k26_26_13)))))))))))))

theorem tableOak850k26 : Table policyOak850k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
