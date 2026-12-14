module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k27 : Mid.Policy := ⟨740, 799, 8, 5, 11114, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak740k27_27_0 : entry policyOak740k27 27 27 254000 142939 2 1 = true := by decide +kernel

private theorem partOak740k27_27_1 : entry policyOak740k27 27 27 142939 112426 3 1 = true := by decide +kernel

private theorem partOak740k27_27_2 : entry policyOak740k27 27 27 112426 87641 4 1 = true := by decide +kernel

private theorem partOak740k27_27_3 : entry policyOak740k27 27 27 87641 71594 4 998 = true := by decide +kernel

private theorem partOak740k27_27_4 : entry policyOak740k27 27 27 71594 61641 5 998 = true := by decide +kernel

private theorem partOak740k27_27_5 : entry policyOak740k27 27 27 61641 57414 5 998 = true := by decide +kernel

private theorem partOak740k27_27_6 : entry policyOak740k27 27 27 57414 54632 5 0 = true := by decide +kernel

private theorem partOak740k27_27_7 : entry policyOak740k27 27 27 54632 51433 5 0 = true := by decide +kernel

private theorem partOak740k27_27_8 : entry policyOak740k27 27 27 51433 47612 5 0 = true := by decide +kernel

private theorem partOak740k27_27_9 : entry policyOak740k27 27 27 47612 43470 5 0 = true := by decide +kernel

private theorem partOak740k27_27_10 : entry policyOak740k27 27 27 43470 38283 5 0 = true := by decide +kernel

private theorem partOak740k27_27_11 : entry policyOak740k27 27 27 38283 32976 4 0 = true := by decide +kernel

private theorem partOak740k27_27_12 : entry policyOak740k27 27 27 32976 25551 4 0 = true := by decide +kernel

private theorem partOak740k27_27_13 : entry policyOak740k27 27 27 25551 14180 4 0 = true := by decide +kernel

private theorem partOak740k27_27_14 : entry policyOak740k27 27 27 14180 0 3 0 = true := by decide +kernel

theorem cOak740k27_27 : Covers policyOak740k27 27 27 :=
  ChainAt.cons partOak740k27_27_0 (ChainAt.cons partOak740k27_27_1 (ChainAt.cons partOak740k27_27_2 (ChainAt.cons partOak740k27_27_3 (ChainAt.cons partOak740k27_27_4 (ChainAt.cons partOak740k27_27_5 (ChainAt.cons partOak740k27_27_6 (ChainAt.cons partOak740k27_27_7 (ChainAt.cons partOak740k27_27_8 (ChainAt.cons partOak740k27_27_9 (ChainAt.cons partOak740k27_27_10 (ChainAt.cons partOak740k27_27_11 (ChainAt.cons partOak740k27_27_12 (ChainAt.cons partOak740k27_27_13 (ChainAt.endAt partOak740k27_27_14))))))))))))))

theorem tableOak740k27 : Table policyOak740k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
