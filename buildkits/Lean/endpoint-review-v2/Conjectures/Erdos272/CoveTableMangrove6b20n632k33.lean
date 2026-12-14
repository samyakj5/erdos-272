module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b20n632k33 : Mid.Policy := ⟨632, 689, 33, 21, 14261, 89975, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b20n632k33_33_0 : entry policyMangrove6b20n632k33 33 33 254000 183732 3 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_1 : entry policyMangrove6b20n632k33 33 33 183732 159300 4 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_2 : entry policyMangrove6b20n632k33 33 33 159300 139210 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_3 : entry policyMangrove6b20n632k33 33 33 139210 128193 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_4 : entry policyMangrove6b20n632k33 33 33 128193 122049 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_5 : entry policyMangrove6b20n632k33 33 33 122049 110263 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_6 : entry policyMangrove6b20n632k33 33 33 110263 97798 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_7 : entry policyMangrove6b20n632k33 33 33 97798 84745 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_8 : entry policyMangrove6b20n632k33 33 33 84745 74318 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_9 : entry policyMangrove6b20n632k33 33 33 74318 66011 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_10 : entry policyMangrove6b20n632k33 33 33 66011 59034 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_11 : entry policyMangrove6b20n632k33 33 33 59034 52541 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_12 : entry policyMangrove6b20n632k33 33 33 52541 46525 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_13 : entry policyMangrove6b20n632k33 33 33 46525 42133 4 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_14 : entry policyMangrove6b20n632k33 33 33 42133 36455 5 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_15 : entry policyMangrove6b20n632k33 33 33 36455 31811 4 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_16 : entry policyMangrove6b20n632k33 33 33 31811 25688 4 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_17 : entry policyMangrove6b20n632k33 33 33 25688 19032 4 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_18 : entry policyMangrove6b20n632k33 33 33 19032 13480 3 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_19 : entry policyMangrove6b20n632k33 33 33 13480 4293 3 0 = true := by decide +kernel

private theorem partMangrove6b20n632k33_33_20 : entry policyMangrove6b20n632k33 33 33 4293 0 2 0 = true := by decide +kernel

theorem cMangrove6b20n632k33_33 : Covers policyMangrove6b20n632k33 33 33 :=
  ChainAt.cons partMangrove6b20n632k33_33_0 (ChainAt.cons partMangrove6b20n632k33_33_1 (ChainAt.cons partMangrove6b20n632k33_33_2 (ChainAt.cons partMangrove6b20n632k33_33_3 (ChainAt.cons partMangrove6b20n632k33_33_4 (ChainAt.cons partMangrove6b20n632k33_33_5 (ChainAt.cons partMangrove6b20n632k33_33_6 (ChainAt.cons partMangrove6b20n632k33_33_7 (ChainAt.cons partMangrove6b20n632k33_33_8 (ChainAt.cons partMangrove6b20n632k33_33_9 (ChainAt.cons partMangrove6b20n632k33_33_10 (ChainAt.cons partMangrove6b20n632k33_33_11 (ChainAt.cons partMangrove6b20n632k33_33_12 (ChainAt.cons partMangrove6b20n632k33_33_13 (ChainAt.cons partMangrove6b20n632k33_33_14 (ChainAt.cons partMangrove6b20n632k33_33_15 (ChainAt.cons partMangrove6b20n632k33_33_16 (ChainAt.cons partMangrove6b20n632k33_33_17 (ChainAt.cons partMangrove6b20n632k33_33_18 (ChainAt.cons partMangrove6b20n632k33_33_19 (ChainAt.endAt partMangrove6b20n632k33_33_20))))))))))))))))))))

theorem tableMangrove6b20n632k33 : Table policyMangrove6b20n632k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b20n632k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
