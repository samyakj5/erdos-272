module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1037 through 1055 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1037k21 : Mid.Policy := ⟨1037, 1055, 8, 5, 6868, 96628, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1037k21 : WorstPoint.checkGains 21 50053 1037 19 = true := by decide +kernel

private theorem partBoth1037k21_21_0 : entry policyBoth1037k21 21 21 254000 173647 2 1 = true := by decide +kernel

private theorem partBoth1037k21_21_1 : entry policyBoth1037k21 21 21 173647 126053 3 1 = true := by decide +kernel

private theorem partBoth1037k21_21_2 : entry policyBoth1037k21 21 21 126053 107882 4 1 = true := by decide +kernel

private theorem partBoth1037k21_21_3 : entry policyBoth1037k21 21 21 107882 83309 4 999 = true := by decide +kernel

private theorem partBoth1037k21_21_4 : entry policyBoth1037k21 21 21 83309 66706 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_5 : entry policyBoth1037k21 21 21 66706 57720 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_6 : entry policyBoth1037k21 21 21 57720 52252 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_7 : entry policyBoth1037k21 21 21 52252 48900 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_8 : entry policyBoth1037k21 21 21 48900 46690 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_9 : entry policyBoth1037k21 21 21 46690 45334 5 999 = true := by decide +kernel

private theorem partBoth1037k21_21_10 : entry policyBoth1037k21 21 21 45334 44018 5 0 = true := by decide +kernel

private theorem partBoth1037k21_21_11 : entry policyBoth1037k21 21 21 44018 41548 5 0 = true := by decide +kernel

private theorem partBoth1037k21_21_12 : entry policyBoth1037k21 21 21 41548 37088 5 0 = true := by decide +kernel

private theorem partBoth1037k21_21_13 : entry policyBoth1037k21 21 21 37088 30452 4 0 = true := by decide +kernel

private theorem partBoth1037k21_21_14 : entry policyBoth1037k21 21 21 30452 17040 4 0 = true := by decide +kernel

private theorem partBoth1037k21_21_15 : entry policyBoth1037k21 21 21 17040 0 3 0 = true := by decide +kernel

theorem cBoth1037k21_21 : Covers policyBoth1037k21 21 21 :=
  ChainAt.cons partBoth1037k21_21_0 (ChainAt.cons partBoth1037k21_21_1 (ChainAt.cons partBoth1037k21_21_2 (ChainAt.cons partBoth1037k21_21_3 (ChainAt.cons partBoth1037k21_21_4 (ChainAt.cons partBoth1037k21_21_5 (ChainAt.cons partBoth1037k21_21_6 (ChainAt.cons partBoth1037k21_21_7 (ChainAt.cons partBoth1037k21_21_8 (ChainAt.cons partBoth1037k21_21_9 (ChainAt.cons partBoth1037k21_21_10 (ChainAt.cons partBoth1037k21_21_11 (ChainAt.cons partBoth1037k21_21_12 (ChainAt.cons partBoth1037k21_21_13 (ChainAt.cons partBoth1037k21_21_14 (ChainAt.endAt partBoth1037k21_21_15)))))))))))))))

theorem tableBoth1037k21 : Table policyBoth1037k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1037k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck
