module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k23 : Mid.Policy := ⟨850, 899, 7, 5, 8879, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k23_23_0 : entry policyOak850k23 23 23 254000 197365 1 1 = true := by decide +kernel

private theorem partOak850k23_23_1 : entry policyOak850k23 23 23 197365 120212 2 1 = true := by decide +kernel

private theorem partOak850k23_23_2 : entry policyOak850k23 23 23 120212 87992 3 1 = true := by decide +kernel

private theorem partOak850k23_23_3 : entry policyOak850k23 23 23 87992 66002 3 998 = true := by decide +kernel

private theorem partOak850k23_23_4 : entry policyOak850k23 23 23 66002 48439 4 998 = true := by decide +kernel

private theorem partOak850k23_23_5 : entry policyOak850k23 23 23 48439 37931 5 998 = true := by decide +kernel

private theorem partOak850k23_23_6 : entry policyOak850k23 23 23 37931 31866 5 998 = true := by decide +kernel

private theorem partOak850k23_23_7 : entry policyOak850k23 23 23 31866 27696 5 998 = true := by decide +kernel

private theorem partOak850k23_23_8 : entry policyOak850k23 23 23 27696 24828 4 0 = true := by decide +kernel

private theorem partOak850k23_23_9 : entry policyOak850k23 23 23 24828 19357 4 0 = true := by decide +kernel

private theorem partOak850k23_23_10 : entry policyOak850k23 23 23 19357 8266 4 0 = true := by decide +kernel

private theorem partOak850k23_23_11 : entry policyOak850k23 23 23 8266 0 2 0 = true := by decide +kernel

theorem cOak850k23_23 : Covers policyOak850k23 23 23 :=
  ChainAt.cons partOak850k23_23_0 (ChainAt.cons partOak850k23_23_1 (ChainAt.cons partOak850k23_23_2 (ChainAt.cons partOak850k23_23_3 (ChainAt.cons partOak850k23_23_4 (ChainAt.cons partOak850k23_23_5 (ChainAt.cons partOak850k23_23_6 (ChainAt.cons partOak850k23_23_7 (ChainAt.cons partOak850k23_23_8 (ChainAt.cons partOak850k23_23_9 (ChainAt.cons partOak850k23_23_10 (ChainAt.endAt partOak850k23_23_11)))))))))))

theorem tableOak850k23 : Table policyOak850k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
