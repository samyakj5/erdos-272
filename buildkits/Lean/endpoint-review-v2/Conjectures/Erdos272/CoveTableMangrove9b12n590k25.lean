module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 590 through 603 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b12n590k25 : Mid.Policy := ⟨590, 603, 25, 13, 13158, 93699, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b12n590k25_25_0 : entry policyMangrove9b12n590k25 25 25 254000 153759 1 1 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_1 : entry policyMangrove9b12n590k25 25 25 153759 100166 2 1 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_2 : entry policyMangrove9b12n590k25 25 25 100166 81782 2 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_3 : entry policyMangrove9b12n590k25 25 25 81782 60182 3 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_4 : entry policyMangrove9b12n590k25 25 25 60182 47086 4 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_5 : entry policyMangrove9b12n590k25 25 25 47086 41337 4 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_6 : entry policyMangrove9b12n590k25 25 25 41337 37206 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_7 : entry policyMangrove9b12n590k25 25 25 37206 34647 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_8 : entry policyMangrove9b12n590k25 25 25 34647 33393 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_9 : entry policyMangrove9b12n590k25 25 25 33393 32102 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_10 : entry policyMangrove9b12n590k25 25 25 32102 31525 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_11 : entry policyMangrove9b12n590k25 25 25 31525 30583 5 998 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_12 : entry policyMangrove9b12n590k25 25 25 30583 29990 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_13 : entry policyMangrove9b12n590k25 25 25 29990 29149 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_14 : entry policyMangrove9b12n590k25 25 25 29149 28047 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_15 : entry policyMangrove9b12n590k25 25 25 28047 25779 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_16 : entry policyMangrove9b12n590k25 25 25 25779 21852 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_17 : entry policyMangrove9b12n590k25 25 25 21852 16167 4 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_18 : entry policyMangrove9b12n590k25 25 25 16167 8765 3 0 = true := by decide +kernel

private theorem partMangrove9b12n590k25_25_19 : entry policyMangrove9b12n590k25 25 25 8765 0 2 0 = true := by decide +kernel

theorem cMangrove9b12n590k25_25 : Covers policyMangrove9b12n590k25 25 25 :=
  ChainAt.cons partMangrove9b12n590k25_25_0 (ChainAt.cons partMangrove9b12n590k25_25_1 (ChainAt.cons partMangrove9b12n590k25_25_2 (ChainAt.cons partMangrove9b12n590k25_25_3 (ChainAt.cons partMangrove9b12n590k25_25_4 (ChainAt.cons partMangrove9b12n590k25_25_5 (ChainAt.cons partMangrove9b12n590k25_25_6 (ChainAt.cons partMangrove9b12n590k25_25_7 (ChainAt.cons partMangrove9b12n590k25_25_8 (ChainAt.cons partMangrove9b12n590k25_25_9 (ChainAt.cons partMangrove9b12n590k25_25_10 (ChainAt.cons partMangrove9b12n590k25_25_11 (ChainAt.cons partMangrove9b12n590k25_25_12 (ChainAt.cons partMangrove9b12n590k25_25_13 (ChainAt.cons partMangrove9b12n590k25_25_14 (ChainAt.cons partMangrove9b12n590k25_25_15 (ChainAt.cons partMangrove9b12n590k25_25_16 (ChainAt.cons partMangrove9b12n590k25_25_17 (ChainAt.cons partMangrove9b12n590k25_25_18 (ChainAt.endAt partMangrove9b12n590k25_25_19)))))))))))))))))))

theorem tableMangrove9b12n590k25 : Table policyMangrove9b12n590k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b12n590k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
