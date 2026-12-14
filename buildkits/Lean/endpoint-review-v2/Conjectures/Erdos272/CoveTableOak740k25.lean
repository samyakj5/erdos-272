module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k25 : Mid.Policy := ⟨740, 799, 8, 5, 10761, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak740k25_25_0 : entry policyOak740k25 25 25 254000 204149 1 1 = true := by decide +kernel

private theorem partOak740k25_25_1 : entry policyOak740k25 25 25 204149 124747 2 1 = true := by decide +kernel

private theorem partOak740k25_25_2 : entry policyOak740k25 25 25 124747 93462 3 1 = true := by decide +kernel

private theorem partOak740k25_25_3 : entry policyOak740k25 25 25 93462 73520 3 998 = true := by decide +kernel

private theorem partOak740k25_25_4 : entry policyOak740k25 25 25 73520 57376 4 998 = true := by decide +kernel

private theorem partOak740k25_25_5 : entry policyOak740k25 25 25 57376 48386 5 998 = true := by decide +kernel

private theorem partOak740k25_25_6 : entry policyOak740k25 25 25 48386 43750 5 998 = true := by decide +kernel

private theorem partOak740k25_25_7 : entry policyOak740k25 25 25 43750 41312 5 998 = true := by decide +kernel

private theorem partOak740k25_25_8 : entry policyOak740k25 25 25 41312 39497 5 998 = true := by decide +kernel

private theorem partOak740k25_25_9 : entry policyOak740k25 25 25 39497 38696 5 998 = true := by decide +kernel

private theorem partOak740k25_25_10 : entry policyOak740k25 25 25 38696 38303 5 998 = true := by decide +kernel

private theorem partOak740k25_25_11 : entry policyOak740k25 25 25 38303 37402 5 0 = true := by decide +kernel

private theorem partOak740k25_25_12 : entry policyOak740k25 25 25 37402 36277 5 0 = true := by decide +kernel

private theorem partOak740k25_25_13 : entry policyOak740k25 25 25 36277 34824 5 0 = true := by decide +kernel

private theorem partOak740k25_25_14 : entry policyOak740k25 25 25 34824 32775 5 0 = true := by decide +kernel

private theorem partOak740k25_25_15 : entry policyOak740k25 25 25 32775 29653 5 0 = true := by decide +kernel

private theorem partOak740k25_25_16 : entry policyOak740k25 25 25 29653 25560 4 0 = true := by decide +kernel

private theorem partOak740k25_25_17 : entry policyOak740k25 25 25 25560 18815 4 0 = true := by decide +kernel

private theorem partOak740k25_25_18 : entry policyOak740k25 25 25 18815 10117 3 0 = true := by decide +kernel

private theorem partOak740k25_25_19 : entry policyOak740k25 25 25 10117 0 2 0 = true := by decide +kernel

theorem cOak740k25_25 : Covers policyOak740k25 25 25 :=
  ChainAt.cons partOak740k25_25_0 (ChainAt.cons partOak740k25_25_1 (ChainAt.cons partOak740k25_25_2 (ChainAt.cons partOak740k25_25_3 (ChainAt.cons partOak740k25_25_4 (ChainAt.cons partOak740k25_25_5 (ChainAt.cons partOak740k25_25_6 (ChainAt.cons partOak740k25_25_7 (ChainAt.cons partOak740k25_25_8 (ChainAt.cons partOak740k25_25_9 (ChainAt.cons partOak740k25_25_10 (ChainAt.cons partOak740k25_25_11 (ChainAt.cons partOak740k25_25_12 (ChainAt.cons partOak740k25_25_13 (ChainAt.cons partOak740k25_25_14 (ChainAt.cons partOak740k25_25_15 (ChainAt.cons partOak740k25_25_16 (ChainAt.cons partOak740k25_25_17 (ChainAt.cons partOak740k25_25_18 (ChainAt.endAt partOak740k25_25_19)))))))))))))))))))

theorem tableOak740k25 : Table policyOak740k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
