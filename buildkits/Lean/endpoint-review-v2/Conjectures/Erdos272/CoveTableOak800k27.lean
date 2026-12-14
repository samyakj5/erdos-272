module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 27 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k27 : Mid.Policy := ⟨800, 849, 3, 2, 10305, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak800k27_27_0 : entry policyOak800k27 27 28 254000 168745 2 1 = true := by decide +kernel

private theorem partOak800k27_27_1 : entry policyOak800k27 27 28 168745 130518 3 1 = true := by decide +kernel

private theorem partOak800k27_27_2 : entry policyOak800k27 27 28 130518 113953 4 1 = true := by decide +kernel

private theorem partOak800k27_27_3 : entry policyOak800k27 27 28 113953 99883 4 1 = true := by decide +kernel

private theorem partOak800k27_27_4 : entry policyOak800k27 27 28 99883 80984 5 998 = true := by decide +kernel

private theorem partOak800k27_27_5 : entry policyOak800k27 27 28 80984 73775 5 998 = true := by decide +kernel

private theorem partOak800k27_27_6 : entry policyOak800k27 27 28 73775 70341 5 0 = true := by decide +kernel

private theorem partOak800k27_27_7 : entry policyOak800k27 27 28 70341 66794 5 0 = true := by decide +kernel

private theorem partOak800k27_27_8 : entry policyOak800k27 27 28 66794 62901 5 0 = true := by decide +kernel

private theorem partOak800k27_27_9 : entry policyOak800k27 27 28 62901 58675 5 0 = true := by decide +kernel

private theorem partOak800k27_27_10 : entry policyOak800k27 27 28 58675 53824 5 0 = true := by decide +kernel

private theorem partOak800k27_27_11 : entry policyOak800k27 27 28 53824 48432 5 0 = true := by decide +kernel

private theorem partOak800k27_27_12 : entry policyOak800k27 27 28 48432 42022 5 0 = true := by decide +kernel

private theorem partOak800k27_27_13 : entry policyOak800k27 27 28 42022 34245 5 0 = true := by decide +kernel

private theorem partOak800k27_27_14 : entry policyOak800k27 27 28 34245 25989 4 0 = true := by decide +kernel

private theorem partOak800k27_27_15 : entry policyOak800k27 27 28 25989 13538 4 0 = true := by decide +kernel

private theorem partOak800k27_27_16 : entry policyOak800k27 27 28 13538 0 3 0 = true := by decide +kernel

theorem cOak800k27_27 : Covers policyOak800k27 27 28 :=
  ChainAt.cons partOak800k27_27_0 (ChainAt.cons partOak800k27_27_1 (ChainAt.cons partOak800k27_27_2 (ChainAt.cons partOak800k27_27_3 (ChainAt.cons partOak800k27_27_4 (ChainAt.cons partOak800k27_27_5 (ChainAt.cons partOak800k27_27_6 (ChainAt.cons partOak800k27_27_7 (ChainAt.cons partOak800k27_27_8 (ChainAt.cons partOak800k27_27_9 (ChainAt.cons partOak800k27_27_10 (ChainAt.cons partOak800k27_27_11 (ChainAt.cons partOak800k27_27_12 (ChainAt.cons partOak800k27_27_13 (ChainAt.cons partOak800k27_27_14 (ChainAt.cons partOak800k27_27_15 (ChainAt.endAt partOak800k27_27_16))))))))))))))))

theorem tableOak800k27 : Table policyOak800k27 27 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak800k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
