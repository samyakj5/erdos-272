module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b13n632k27 : Mid.Policy := ⟨632, 689, 27, 14, 12997, 94286, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b13n632k27_27_0 : entry policyMangrove10b13n632k27 27 27 254000 176285 1 1 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_1 : entry policyMangrove10b13n632k27 27 27 176285 111263 2 1 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_2 : entry policyMangrove10b13n632k27 27 27 111263 80349 3 1 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_3 : entry policyMangrove10b13n632k27 27 27 80349 58713 4 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_4 : entry policyMangrove10b13n632k27 27 27 58713 50525 4 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_5 : entry policyMangrove10b13n632k27 27 27 50525 45378 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_6 : entry policyMangrove10b13n632k27 27 27 45378 42576 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_7 : entry policyMangrove10b13n632k27 27 27 42576 40820 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_8 : entry policyMangrove10b13n632k27 27 27 40820 39429 5 998 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_9 : entry policyMangrove10b13n632k27 27 27 39429 38780 5 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_10 : entry policyMangrove10b13n632k27 27 27 38780 37972 5 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_11 : entry policyMangrove10b13n632k27 27 27 37972 37101 5 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_12 : entry policyMangrove10b13n632k27 27 27 37101 35863 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_13 : entry policyMangrove10b13n632k27 27 27 35863 34304 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_14 : entry policyMangrove10b13n632k27 27 27 34304 32390 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_15 : entry policyMangrove10b13n632k27 27 27 32390 29968 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_16 : entry policyMangrove10b13n632k27 27 27 29968 26098 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_17 : entry policyMangrove10b13n632k27 27 27 26098 20133 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_18 : entry policyMangrove10b13n632k27 27 27 20133 10927 4 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_19 : entry policyMangrove10b13n632k27 27 27 10927 3848 2 0 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_20 : entry policyMangrove10b13n632k27 27 27 3848 509 1 1 = true := by decide +kernel

private theorem partMangrove10b13n632k27_27_21 : entry policyMangrove10b13n632k27 27 27 509 0 1 1 = true := by decide +kernel

theorem cMangrove10b13n632k27_27 : Covers policyMangrove10b13n632k27 27 27 :=
  ChainAt.cons partMangrove10b13n632k27_27_0 (ChainAt.cons partMangrove10b13n632k27_27_1 (ChainAt.cons partMangrove10b13n632k27_27_2 (ChainAt.cons partMangrove10b13n632k27_27_3 (ChainAt.cons partMangrove10b13n632k27_27_4 (ChainAt.cons partMangrove10b13n632k27_27_5 (ChainAt.cons partMangrove10b13n632k27_27_6 (ChainAt.cons partMangrove10b13n632k27_27_7 (ChainAt.cons partMangrove10b13n632k27_27_8 (ChainAt.cons partMangrove10b13n632k27_27_9 (ChainAt.cons partMangrove10b13n632k27_27_10 (ChainAt.cons partMangrove10b13n632k27_27_11 (ChainAt.cons partMangrove10b13n632k27_27_12 (ChainAt.cons partMangrove10b13n632k27_27_13 (ChainAt.cons partMangrove10b13n632k27_27_14 (ChainAt.cons partMangrove10b13n632k27_27_15 (ChainAt.cons partMangrove10b13n632k27_27_16 (ChainAt.cons partMangrove10b13n632k27_27_17 (ChainAt.cons partMangrove10b13n632k27_27_18 (ChainAt.cons partMangrove10b13n632k27_27_19 (ChainAt.cons partMangrove10b13n632k27_27_20 (ChainAt.endAt partMangrove10b13n632k27_27_21)))))))))))))))))))))

theorem tableMangrove10b13n632k27 : Table policyMangrove10b13n632k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b13n632k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
