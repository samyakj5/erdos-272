module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b13n661k23 : Mid.Policy := ⟨661, 689, 23, 14, 11311, 93418, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b13n661k23_23_0 : entry policyMangrove10b13n661k23 23 23 254000 159230 1 1 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_1 : entry policyMangrove10b13n661k23 23 23 159230 102931 2 1 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_2 : entry policyMangrove10b13n661k23 23 23 102931 83044 2 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_3 : entry policyMangrove10b13n661k23 23 23 83044 59860 3 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_4 : entry policyMangrove10b13n661k23 23 23 59860 45919 4 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_5 : entry policyMangrove10b13n661k23 23 23 45919 39453 4 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_6 : entry policyMangrove10b13n661k23 23 23 39453 35153 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_7 : entry policyMangrove10b13n661k23 23 23 35153 32281 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_8 : entry policyMangrove10b13n661k23 23 23 32281 29649 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_9 : entry policyMangrove10b13n661k23 23 23 29649 28260 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_10 : entry policyMangrove10b13n661k23 23 23 28260 26915 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_11 : entry policyMangrove10b13n661k23 23 23 26915 26167 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_12 : entry policyMangrove10b13n661k23 23 23 26167 25731 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_13 : entry policyMangrove10b13n661k23 23 23 25731 25497 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_14 : entry policyMangrove10b13n661k23 23 23 25497 25360 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_15 : entry policyMangrove10b13n661k23 23 23 25360 24092 5 998 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_16 : entry policyMangrove10b13n661k23 23 23 24092 22443 4 0 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_17 : entry policyMangrove10b13n661k23 23 23 22443 19003 4 0 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_18 : entry policyMangrove10b13n661k23 23 23 19003 12299 4 0 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_19 : entry policyMangrove10b13n661k23 23 23 12299 801 3 0 = true := by decide +kernel

private theorem partMangrove10b13n661k23_23_20 : entry policyMangrove10b13n661k23 23 23 801 0 1 1 = true := by decide +kernel

theorem cMangrove10b13n661k23_23 : Covers policyMangrove10b13n661k23 23 23 :=
  ChainAt.cons partMangrove10b13n661k23_23_0 (ChainAt.cons partMangrove10b13n661k23_23_1 (ChainAt.cons partMangrove10b13n661k23_23_2 (ChainAt.cons partMangrove10b13n661k23_23_3 (ChainAt.cons partMangrove10b13n661k23_23_4 (ChainAt.cons partMangrove10b13n661k23_23_5 (ChainAt.cons partMangrove10b13n661k23_23_6 (ChainAt.cons partMangrove10b13n661k23_23_7 (ChainAt.cons partMangrove10b13n661k23_23_8 (ChainAt.cons partMangrove10b13n661k23_23_9 (ChainAt.cons partMangrove10b13n661k23_23_10 (ChainAt.cons partMangrove10b13n661k23_23_11 (ChainAt.cons partMangrove10b13n661k23_23_12 (ChainAt.cons partMangrove10b13n661k23_23_13 (ChainAt.cons partMangrove10b13n661k23_23_14 (ChainAt.cons partMangrove10b13n661k23_23_15 (ChainAt.cons partMangrove10b13n661k23_23_16 (ChainAt.cons partMangrove10b13n661k23_23_17 (ChainAt.cons partMangrove10b13n661k23_23_18 (ChainAt.cons partMangrove10b13n661k23_23_19 (ChainAt.endAt partMangrove10b13n661k23_23_20))))))))))))))))))))

theorem tableMangrove10b13n661k23 : Table policyMangrove10b13n661k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b13n661k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
