module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 775 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k26 : Mid.Policy := ⟨740, 775, 8, 5, 10720, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak740k26_26_0 : entry policyOak740k26 26 26 254000 144097 2 1 = true := by decide +kernel

private theorem partOak740k26_26_1 : entry policyOak740k26 26 26 144097 114365 3 1 = true := by decide +kernel

private theorem partOak740k26_26_2 : entry policyOak740k26 26 26 114365 90896 4 1 = true := by decide +kernel

private theorem partOak740k26_26_3 : entry policyOak740k26 26 26 90896 72012 4 998 = true := by decide +kernel

private theorem partOak740k26_26_4 : entry policyOak740k26 26 26 72012 61348 5 998 = true := by decide +kernel

private theorem partOak740k26_26_5 : entry policyOak740k26 26 26 61348 56611 5 998 = true := by decide +kernel

private theorem partOak740k26_26_6 : entry policyOak740k26 26 26 56611 54590 5 998 = true := by decide +kernel

private theorem partOak740k26_26_7 : entry policyOak740k26 26 26 54590 52357 5 0 = true := by decide +kernel

private theorem partOak740k26_26_8 : entry policyOak740k26 26 26 52357 49817 5 0 = true := by decide +kernel

private theorem partOak740k26_26_9 : entry policyOak740k26 26 26 49817 46665 5 0 = true := by decide +kernel

private theorem partOak740k26_26_10 : entry policyOak740k26 26 26 46665 43118 5 0 = true := by decide +kernel

private theorem partOak740k26_26_11 : entry policyOak740k26 26 26 43118 38476 5 0 = true := by decide +kernel

private theorem partOak740k26_26_12 : entry policyOak740k26 26 26 38476 33801 4 0 = true := by decide +kernel

private theorem partOak740k26_26_13 : entry policyOak740k26 26 26 33801 27046 4 0 = true := by decide +kernel

private theorem partOak740k26_26_14 : entry policyOak740k26 26 26 27046 17131 4 0 = true := by decide +kernel

private theorem partOak740k26_26_15 : entry policyOak740k26 26 26 17131 4032 3 0 = true := by decide +kernel

private theorem partOak740k26_26_16 : entry policyOak740k26 26 26 4032 0 1 1 = true := by decide +kernel

theorem cOak740k26_26 : Covers policyOak740k26 26 26 :=
  ChainAt.cons partOak740k26_26_0 (ChainAt.cons partOak740k26_26_1 (ChainAt.cons partOak740k26_26_2 (ChainAt.cons partOak740k26_26_3 (ChainAt.cons partOak740k26_26_4 (ChainAt.cons partOak740k26_26_5 (ChainAt.cons partOak740k26_26_6 (ChainAt.cons partOak740k26_26_7 (ChainAt.cons partOak740k26_26_8 (ChainAt.cons partOak740k26_26_9 (ChainAt.cons partOak740k26_26_10 (ChainAt.cons partOak740k26_26_11 (ChainAt.cons partOak740k26_26_12 (ChainAt.cons partOak740k26_26_13 (ChainAt.cons partOak740k26_26_14 (ChainAt.cons partOak740k26_26_15 (ChainAt.endAt partOak740k26_26_16))))))))))))))))

theorem tableOak740k26 : Table policyOak740k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
