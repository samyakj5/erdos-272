module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k26 : Mid.Policy := ⟨800, 849, 3, 2, 9980, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak800k26_26_0 : entry policyOak800k26 26 26 254000 148182 2 1 = true := by decide +kernel

private theorem partOak800k26_26_1 : entry policyOak800k26 26 26 148182 115022 3 1 = true := by decide +kernel

private theorem partOak800k26_26_2 : entry policyOak800k26 26 26 115022 89975 4 1 = true := by decide +kernel

private theorem partOak800k26_26_3 : entry policyOak800k26 26 26 89975 72201 4 998 = true := by decide +kernel

private theorem partOak800k26_26_4 : entry policyOak800k26 26 26 72201 60742 5 998 = true := by decide +kernel

private theorem partOak800k26_26_5 : entry policyOak800k26 26 26 60742 56119 5 998 = true := by decide +kernel

private theorem partOak800k26_26_6 : entry policyOak800k26 26 26 56119 53431 5 0 = true := by decide +kernel

private theorem partOak800k26_26_7 : entry policyOak800k26 26 26 53431 50325 5 0 = true := by decide +kernel

private theorem partOak800k26_26_8 : entry policyOak800k26 26 26 50325 46564 5 0 = true := by decide +kernel

private theorem partOak800k26_26_9 : entry policyOak800k26 26 26 46564 41719 5 0 = true := by decide +kernel

private theorem partOak800k26_26_10 : entry policyOak800k26 26 26 41719 35291 5 0 = true := by decide +kernel

private theorem partOak800k26_26_11 : entry policyOak800k26 26 26 35291 28430 4 0 = true := by decide +kernel

private theorem partOak800k26_26_12 : entry policyOak800k26 26 26 28430 17683 4 0 = true := by decide +kernel

private theorem partOak800k26_26_13 : entry policyOak800k26 26 26 17683 3737 3 0 = true := by decide +kernel

private theorem partOak800k26_26_14 : entry policyOak800k26 26 26 3737 0 1 1 = true := by decide +kernel

theorem cOak800k26_26 : Covers policyOak800k26 26 26 :=
  ChainAt.cons partOak800k26_26_0 (ChainAt.cons partOak800k26_26_1 (ChainAt.cons partOak800k26_26_2 (ChainAt.cons partOak800k26_26_3 (ChainAt.cons partOak800k26_26_4 (ChainAt.cons partOak800k26_26_5 (ChainAt.cons partOak800k26_26_6 (ChainAt.cons partOak800k26_26_7 (ChainAt.cons partOak800k26_26_8 (ChainAt.cons partOak800k26_26_9 (ChainAt.cons partOak800k26_26_10 (ChainAt.cons partOak800k26_26_11 (ChainAt.cons partOak800k26_26_12 (ChainAt.cons partOak800k26_26_13 (ChainAt.endAt partOak800k26_26_14))))))))))))))

theorem tableOak800k26 : Table policyOak800k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
