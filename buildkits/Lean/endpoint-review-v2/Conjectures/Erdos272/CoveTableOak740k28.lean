module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k28 : Mid.Policy := ⟨740, 799, 8, 5, 11559, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak740k28_28_0 : entry policyOak740k28 28 30 254000 188577 2 1 = true := by decide +kernel

private theorem partOak740k28_28_1 : entry policyOak740k28 28 30 188577 149233 3 1 = true := by decide +kernel

private theorem partOak740k28_28_2 : entry policyOak740k28 28 30 149233 129226 4 1 = true := by decide +kernel

private theorem partOak740k28_28_3 : entry policyOak740k28 28 30 129226 122873 5 1 = true := by decide +kernel

private theorem partOak740k28_28_4 : entry policyOak740k28 28 30 122873 113288 5 1 = true := by decide +kernel

private theorem partOak740k28_28_5 : entry policyOak740k28 28 30 113288 106737 5 1 = true := by decide +kernel

private theorem partOak740k28_28_6 : entry policyOak740k28 28 30 106737 96421 5 998 = true := by decide +kernel

private theorem partOak740k28_28_7 : entry policyOak740k28 28 30 96421 92443 5 998 = true := by decide +kernel

private theorem partOak740k28_28_8 : entry policyOak740k28 28 30 92443 89673 5 0 = true := by decide +kernel

private theorem partOak740k28_28_9 : entry policyOak740k28 28 30 89673 87011 5 0 = true := by decide +kernel

private theorem partOak740k28_28_10 : entry policyOak740k28 28 30 87011 84530 5 0 = true := by decide +kernel

private theorem partOak740k28_28_11 : entry policyOak740k28 28 30 84530 82009 5 0 = true := by decide +kernel

private theorem partOak740k28_28_12 : entry policyOak740k28 28 30 82009 79614 5 0 = true := by decide +kernel

private theorem partOak740k28_28_13 : entry policyOak740k28 28 30 79614 77293 5 0 = true := by decide +kernel

private theorem partOak740k28_28_14 : entry policyOak740k28 28 30 77293 74896 5 0 = true := by decide +kernel

private theorem partOak740k28_28_15 : entry policyOak740k28 28 30 74896 72447 5 0 = true := by decide +kernel

private theorem partOak740k28_28_16 : entry policyOak740k28 28 30 72447 69982 5 0 = true := by decide +kernel

private theorem partOak740k28_28_17 : entry policyOak740k28 28 30 69982 67500 5 0 = true := by decide +kernel

private theorem partOak740k28_28_18 : entry policyOak740k28 28 30 67500 64961 5 0 = true := by decide +kernel

private theorem partOak740k28_28_19 : entry policyOak740k28 28 30 64961 62244 5 0 = true := by decide +kernel

private theorem partOak740k28_28_20 : entry policyOak740k28 28 30 62244 59443 5 0 = true := by decide +kernel

private theorem partOak740k28_28_21 : entry policyOak740k28 28 30 59443 56375 5 0 = true := by decide +kernel

private theorem partOak740k28_28_22 : entry policyOak740k28 28 30 56375 53232 5 0 = true := by decide +kernel

private theorem partOak740k28_28_23 : entry policyOak740k28 28 30 53232 49706 5 0 = true := by decide +kernel

private theorem partOak740k28_28_24 : entry policyOak740k28 28 30 49706 45460 5 0 = true := by decide +kernel

private theorem partOak740k28_28_25 : entry policyOak740k28 28 30 45460 40924 5 0 = true := by decide +kernel

private theorem partOak740k28_28_26 : entry policyOak740k28 28 30 40924 35422 5 0 = true := by decide +kernel

private theorem partOak740k28_28_27 : entry policyOak740k28 28 30 35422 29703 4 0 = true := by decide +kernel

private theorem partOak740k28_28_28 : entry policyOak740k28 28 30 29703 21852 4 0 = true := by decide +kernel

private theorem partOak740k28_28_29 : entry policyOak740k28 28 30 21852 9235 4 0 = true := by decide +kernel

private theorem partOak740k28_28_30 : entry policyOak740k28 28 30 9235 0 2 0 = true := by decide +kernel

theorem cOak740k28_28 : Covers policyOak740k28 28 30 :=
  ChainAt.cons partOak740k28_28_0 (ChainAt.cons partOak740k28_28_1 (ChainAt.cons partOak740k28_28_2 (ChainAt.cons partOak740k28_28_3 (ChainAt.cons partOak740k28_28_4 (ChainAt.cons partOak740k28_28_5 (ChainAt.cons partOak740k28_28_6 (ChainAt.cons partOak740k28_28_7 (ChainAt.cons partOak740k28_28_8 (ChainAt.cons partOak740k28_28_9 (ChainAt.cons partOak740k28_28_10 (ChainAt.cons partOak740k28_28_11 (ChainAt.cons partOak740k28_28_12 (ChainAt.cons partOak740k28_28_13 (ChainAt.cons partOak740k28_28_14 (ChainAt.cons partOak740k28_28_15 (ChainAt.cons partOak740k28_28_16 (ChainAt.cons partOak740k28_28_17 (ChainAt.cons partOak740k28_28_18 (ChainAt.cons partOak740k28_28_19 (ChainAt.cons partOak740k28_28_20 (ChainAt.cons partOak740k28_28_21 (ChainAt.cons partOak740k28_28_22 (ChainAt.cons partOak740k28_28_23 (ChainAt.cons partOak740k28_28_24 (ChainAt.cons partOak740k28_28_25 (ChainAt.cons partOak740k28_28_26 (ChainAt.cons partOak740k28_28_27 (ChainAt.cons partOak740k28_28_28 (ChainAt.cons partOak740k28_28_29 (ChainAt.endAt partOak740k28_28_30))))))))))))))))))))))))))))))

theorem tableOak740k28 : Table policyOak740k28 28 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
