module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k25 : Mid.Policy := ⟨800, 849, 3, 2, 9904, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak800k25_25_0 : entry policyOak800k25 25 25 254000 217800 1 1 = true := by decide +kernel

private theorem partOak800k25_25_1 : entry policyOak800k25 25 25 217800 128372 2 1 = true := by decide +kernel

private theorem partOak800k25_25_2 : entry policyOak800k25 25 25 128372 100851 3 1 = true := by decide +kernel

private theorem partOak800k25_25_3 : entry policyOak800k25 25 25 100851 76648 3 998 = true := by decide +kernel

private theorem partOak800k25_25_4 : entry policyOak800k25 25 25 76648 57739 4 998 = true := by decide +kernel

private theorem partOak800k25_25_5 : entry policyOak800k25 25 25 57739 46990 5 998 = true := by decide +kernel

private theorem partOak800k25_25_6 : entry policyOak800k25 25 25 46990 41615 5 998 = true := by decide +kernel

private theorem partOak800k25_25_7 : entry policyOak800k25 25 25 41615 38845 5 998 = true := by decide +kernel

private theorem partOak800k25_25_8 : entry policyOak800k25 25 25 38845 34960 5 0 = true := by decide +kernel

private theorem partOak800k25_25_9 : entry policyOak800k25 25 25 34960 30877 4 0 = true := by decide +kernel

private theorem partOak800k25_25_10 : entry policyOak800k25 25 25 30877 24847 4 0 = true := by decide +kernel

private theorem partOak800k25_25_11 : entry policyOak800k25 25 25 24847 14574 4 0 = true := by decide +kernel

private theorem partOak800k25_25_12 : entry policyOak800k25 25 25 14574 0 3 0 = true := by decide +kernel

theorem cOak800k25_25 : Covers policyOak800k25 25 25 :=
  ChainAt.cons partOak800k25_25_0 (ChainAt.cons partOak800k25_25_1 (ChainAt.cons partOak800k25_25_2 (ChainAt.cons partOak800k25_25_3 (ChainAt.cons partOak800k25_25_4 (ChainAt.cons partOak800k25_25_5 (ChainAt.cons partOak800k25_25_6 (ChainAt.cons partOak800k25_25_7 (ChainAt.cons partOak800k25_25_8 (ChainAt.cons partOak800k25_25_9 (ChainAt.cons partOak800k25_25_10 (ChainAt.cons partOak800k25_25_11 (ChainAt.endAt partOak800k25_25_12))))))))))))

theorem tableOak800k25 : Table policyOak800k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
