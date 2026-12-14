module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 33 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k33 : Mid.Policy := ⟨800, 849, 3, 2, 12054, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak800k33_33_0 : entry policyOak800k33 33 39 254000 187997 3 0 = true := by decide +kernel

private theorem partOak800k33_33_1 : entry policyOak800k33 33 39 187997 151987 5 0 = true := by decide +kernel

private theorem partOak800k33_33_2 : entry policyOak800k33 33 39 151987 130861 5 0 = true := by decide +kernel

private theorem partOak800k33_33_3 : entry policyOak800k33 33 39 130861 118179 5 0 = true := by decide +kernel

private theorem partOak800k33_33_4 : entry policyOak800k33 33 39 118179 100599 5 0 = true := by decide +kernel

private theorem partOak800k33_33_5 : entry policyOak800k33 33 39 100599 80654 5 0 = true := by decide +kernel

private theorem partOak800k33_33_6 : entry policyOak800k33 33 39 80654 64265 5 0 = true := by decide +kernel

private theorem partOak800k33_33_7 : entry policyOak800k33 33 39 64265 53935 4 0 = true := by decide +kernel

private theorem partOak800k33_33_8 : entry policyOak800k33 33 39 53935 44128 4 0 = true := by decide +kernel

private theorem partOak800k33_33_9 : entry policyOak800k33 33 39 44128 34129 4 0 = true := by decide +kernel

private theorem partOak800k33_33_10 : entry policyOak800k33 33 39 34129 22809 4 0 = true := by decide +kernel

private theorem partOak800k33_33_11 : entry policyOak800k33 33 39 22809 13133 3 0 = true := by decide +kernel

private theorem partOak800k33_33_12 : entry policyOak800k33 33 39 13133 0 3 0 = true := by decide +kernel

theorem cOak800k33_33 : Covers policyOak800k33 33 39 :=
  ChainAt.cons partOak800k33_33_0 (ChainAt.cons partOak800k33_33_1 (ChainAt.cons partOak800k33_33_2 (ChainAt.cons partOak800k33_33_3 (ChainAt.cons partOak800k33_33_4 (ChainAt.cons partOak800k33_33_5 (ChainAt.cons partOak800k33_33_6 (ChainAt.cons partOak800k33_33_7 (ChainAt.cons partOak800k33_33_8 (ChainAt.cons partOak800k33_33_9 (ChainAt.cons partOak800k33_33_10 (ChainAt.cons partOak800k33_33_11 (ChainAt.endAt partOak800k33_33_12))))))))))))

theorem tableOak800k33 : Table policyOak800k33 33 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
