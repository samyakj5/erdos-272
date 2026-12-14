module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 27 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k27 : Mid.Policy := ⟨850, 899, 7, 5, 9694, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k27_27_0 : entry policyOak850k27 27 28 254000 175924 2 1 = true := by decide +kernel

private theorem partOak850k27_27_1 : entry policyOak850k27 27 28 175924 134762 3 1 = true := by decide +kernel

private theorem partOak850k27_27_2 : entry policyOak850k27 27 28 134762 116531 4 1 = true := by decide +kernel

private theorem partOak850k27_27_3 : entry policyOak850k27 27 28 116531 97978 5 1 = true := by decide +kernel

private theorem partOak850k27_27_4 : entry policyOak850k27 27 28 97978 81102 5 998 = true := by decide +kernel

private theorem partOak850k27_27_5 : entry policyOak850k27 27 28 81102 74681 5 998 = true := by decide +kernel

private theorem partOak850k27_27_6 : entry policyOak850k27 27 28 74681 70350 5 0 = true := by decide +kernel

private theorem partOak850k27_27_7 : entry policyOak850k27 27 28 70350 65637 5 0 = true := by decide +kernel

private theorem partOak850k27_27_8 : entry policyOak850k27 27 28 65637 60509 5 0 = true := by decide +kernel

private theorem partOak850k27_27_9 : entry policyOak850k27 27 28 60509 54882 5 0 = true := by decide +kernel

private theorem partOak850k27_27_10 : entry policyOak850k27 27 28 54882 48375 5 0 = true := by decide +kernel

private theorem partOak850k27_27_11 : entry policyOak850k27 27 28 48375 40783 5 0 = true := by decide +kernel

private theorem partOak850k27_27_12 : entry policyOak850k27 27 28 40783 31154 5 0 = true := by decide +kernel

private theorem partOak850k27_27_13 : entry policyOak850k27 27 28 31154 20029 4 0 = true := by decide +kernel

private theorem partOak850k27_27_14 : entry policyOak850k27 27 28 20029 7000 3 0 = true := by decide +kernel

private theorem partOak850k27_27_15 : entry policyOak850k27 27 28 7000 0 2 0 = true := by decide +kernel

theorem cOak850k27_27 : Covers policyOak850k27 27 28 :=
  ChainAt.cons partOak850k27_27_0 (ChainAt.cons partOak850k27_27_1 (ChainAt.cons partOak850k27_27_2 (ChainAt.cons partOak850k27_27_3 (ChainAt.cons partOak850k27_27_4 (ChainAt.cons partOak850k27_27_5 (ChainAt.cons partOak850k27_27_6 (ChainAt.cons partOak850k27_27_7 (ChainAt.cons partOak850k27_27_8 (ChainAt.cons partOak850k27_27_9 (ChainAt.cons partOak850k27_27_10 (ChainAt.cons partOak850k27_27_11 (ChainAt.cons partOak850k27_27_12 (ChainAt.cons partOak850k27_27_13 (ChainAt.cons partOak850k27_27_14 (ChainAt.endAt partOak850k27_27_15)))))))))))))))

theorem tableOak850k27 : Table policyOak850k27 27 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
