module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 885 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k24 : Mid.Policy := ⟨850, 885, 7, 5, 8978, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak850k24_24_0 : entry policyOak850k24 24 24 254000 235013 1 1 = true := by decide +kernel

private theorem partOak850k24_24_1 : entry policyOak850k24 24 24 235013 137468 2 1 = true := by decide +kernel

private theorem partOak850k24_24_2 : entry policyOak850k24 24 24 137468 108083 3 1 = true := by decide +kernel

private theorem partOak850k24_24_3 : entry policyOak850k24 24 24 108083 83591 3 998 = true := by decide +kernel

private theorem partOak850k24_24_4 : entry policyOak850k24 24 24 83591 63395 4 998 = true := by decide +kernel

private theorem partOak850k24_24_5 : entry policyOak850k24 24 24 63395 51502 5 998 = true := by decide +kernel

private theorem partOak850k24_24_6 : entry policyOak850k24 24 24 51502 46036 5 998 = true := by decide +kernel

private theorem partOak850k24_24_7 : entry policyOak850k24 24 24 46036 43245 5 998 = true := by decide +kernel

private theorem partOak850k24_24_8 : entry policyOak850k24 24 24 43245 41845 5 998 = true := by decide +kernel

private theorem partOak850k24_24_9 : entry policyOak850k24 24 24 41845 40785 5 998 = true := by decide +kernel

private theorem partOak850k24_24_10 : entry policyOak850k24 24 24 40785 39654 5 0 = true := by decide +kernel

private theorem partOak850k24_24_11 : entry policyOak850k24 24 24 39654 37881 5 0 = true := by decide +kernel

private theorem partOak850k24_24_12 : entry policyOak850k24 24 24 37881 35416 5 0 = true := by decide +kernel

private theorem partOak850k24_24_13 : entry policyOak850k24 24 24 35416 31821 5 0 = true := by decide +kernel

private theorem partOak850k24_24_14 : entry policyOak850k24 24 24 31821 27429 4 0 = true := by decide +kernel

private theorem partOak850k24_24_15 : entry policyOak850k24 24 24 27429 19848 4 0 = true := by decide +kernel

private theorem partOak850k24_24_16 : entry policyOak850k24 24 24 19848 5953 4 0 = true := by decide +kernel

private theorem partOak850k24_24_17 : entry policyOak850k24 24 24 5953 0 2 0 = true := by decide +kernel

theorem cOak850k24_24 : Covers policyOak850k24 24 24 :=
  ChainAt.cons partOak850k24_24_0 (ChainAt.cons partOak850k24_24_1 (ChainAt.cons partOak850k24_24_2 (ChainAt.cons partOak850k24_24_3 (ChainAt.cons partOak850k24_24_4 (ChainAt.cons partOak850k24_24_5 (ChainAt.cons partOak850k24_24_6 (ChainAt.cons partOak850k24_24_7 (ChainAt.cons partOak850k24_24_8 (ChainAt.cons partOak850k24_24_9 (ChainAt.cons partOak850k24_24_10 (ChainAt.cons partOak850k24_24_11 (ChainAt.cons partOak850k24_24_12 (ChainAt.cons partOak850k24_24_13 (ChainAt.cons partOak850k24_24_14 (ChainAt.cons partOak850k24_24_15 (ChainAt.cons partOak850k24_24_16 (ChainAt.endAt partOak850k24_24_17)))))))))))))))))

theorem tableOak850k24 : Table policyOak850k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
