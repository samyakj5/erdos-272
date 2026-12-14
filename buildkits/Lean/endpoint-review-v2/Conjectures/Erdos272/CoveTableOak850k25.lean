module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k25 : Mid.Policy := ⟨850, 899, 7, 5, 9315, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k25_25_0 : entry policyOak850k25 25 25 254000 236189 1 1 = true := by decide +kernel

private theorem partOak850k25_25_1 : entry policyOak850k25 25 25 236189 136741 2 1 = true := by decide +kernel

private theorem partOak850k25_25_2 : entry policyOak850k25 25 25 136741 106135 3 1 = true := by decide +kernel

private theorem partOak850k25_25_3 : entry policyOak850k25 25 25 106135 82878 3 998 = true := by decide +kernel

private theorem partOak850k25_25_4 : entry policyOak850k25 25 25 82878 62820 4 998 = true := by decide +kernel

private theorem partOak850k25_25_5 : entry policyOak850k25 25 25 62820 50423 5 998 = true := by decide +kernel

private theorem partOak850k25_25_6 : entry policyOak850k25 25 25 50423 44874 5 998 = true := by decide +kernel

private theorem partOak850k25_25_7 : entry policyOak850k25 25 25 44874 42313 5 998 = true := by decide +kernel

private theorem partOak850k25_25_8 : entry policyOak850k25 25 25 42313 38599 5 0 = true := by decide +kernel

private theorem partOak850k25_25_9 : entry policyOak850k25 25 25 38599 33780 5 0 = true := by decide +kernel

private theorem partOak850k25_25_10 : entry policyOak850k25 25 25 33780 28226 4 0 = true := by decide +kernel

private theorem partOak850k25_25_11 : entry policyOak850k25 25 25 28226 19240 4 0 = true := by decide +kernel

private theorem partOak850k25_25_12 : entry policyOak850k25 25 25 19240 7953 3 0 = true := by decide +kernel

private theorem partOak850k25_25_13 : entry policyOak850k25 25 25 7953 0 2 0 = true := by decide +kernel

theorem cOak850k25_25 : Covers policyOak850k25 25 25 :=
  ChainAt.cons partOak850k25_25_0 (ChainAt.cons partOak850k25_25_1 (ChainAt.cons partOak850k25_25_2 (ChainAt.cons partOak850k25_25_3 (ChainAt.cons partOak850k25_25_4 (ChainAt.cons partOak850k25_25_5 (ChainAt.cons partOak850k25_25_6 (ChainAt.cons partOak850k25_25_7 (ChainAt.cons partOak850k25_25_8 (ChainAt.cons partOak850k25_25_9 (ChainAt.cons partOak850k25_25_10 (ChainAt.cons partOak850k25_25_11 (ChainAt.cons partOak850k25_25_12 (ChainAt.endAt partOak850k25_25_13)))))))))))))

theorem tableOak850k25 : Table policyOak850k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
