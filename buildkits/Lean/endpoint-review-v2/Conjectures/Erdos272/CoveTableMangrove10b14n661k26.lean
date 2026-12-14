module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b14n661k26 : Mid.Policy := ⟨661, 689, 26, 15, 11948, 93597, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b14n661k26_26_0 : entry policyMangrove10b14n661k26 26 26 254000 201412 1 1 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_1 : entry policyMangrove10b14n661k26 26 26 201412 123194 2 1 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_2 : entry policyMangrove10b14n661k26 26 26 123194 92472 3 1 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_3 : entry policyMangrove10b14n661k26 26 26 92472 75164 3 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_4 : entry policyMangrove10b14n661k26 26 26 75164 60516 4 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_5 : entry policyMangrove10b14n661k26 26 26 60516 52609 5 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_6 : entry policyMangrove10b14n661k26 26 26 52609 49333 5 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_7 : entry policyMangrove10b14n661k26 26 26 49333 47267 5 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_8 : entry policyMangrove10b14n661k26 26 26 47267 46430 5 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_9 : entry policyMangrove10b14n661k26 26 26 46430 45582 5 998 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_10 : entry policyMangrove10b14n661k26 26 26 45582 45025 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_11 : entry policyMangrove10b14n661k26 26 26 45025 44418 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_12 : entry policyMangrove10b14n661k26 26 26 44418 43711 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_13 : entry policyMangrove10b14n661k26 26 26 43711 42948 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_14 : entry policyMangrove10b14n661k26 26 26 42948 41954 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_15 : entry policyMangrove10b14n661k26 26 26 41954 40843 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_16 : entry policyMangrove10b14n661k26 26 26 40843 39094 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_17 : entry policyMangrove10b14n661k26 26 26 39094 36593 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_18 : entry policyMangrove10b14n661k26 26 26 36593 33629 5 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_19 : entry policyMangrove10b14n661k26 26 26 33629 29936 4 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_20 : entry policyMangrove10b14n661k26 26 26 29936 25121 4 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_21 : entry policyMangrove10b14n661k26 26 26 25121 17046 4 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_22 : entry policyMangrove10b14n661k26 26 26 17046 7477 3 0 = true := by decide +kernel

private theorem partMangrove10b14n661k26_26_23 : entry policyMangrove10b14n661k26 26 26 7477 0 2 0 = true := by decide +kernel

theorem cMangrove10b14n661k26_26 : Covers policyMangrove10b14n661k26 26 26 :=
  ChainAt.cons partMangrove10b14n661k26_26_0 (ChainAt.cons partMangrove10b14n661k26_26_1 (ChainAt.cons partMangrove10b14n661k26_26_2 (ChainAt.cons partMangrove10b14n661k26_26_3 (ChainAt.cons partMangrove10b14n661k26_26_4 (ChainAt.cons partMangrove10b14n661k26_26_5 (ChainAt.cons partMangrove10b14n661k26_26_6 (ChainAt.cons partMangrove10b14n661k26_26_7 (ChainAt.cons partMangrove10b14n661k26_26_8 (ChainAt.cons partMangrove10b14n661k26_26_9 (ChainAt.cons partMangrove10b14n661k26_26_10 (ChainAt.cons partMangrove10b14n661k26_26_11 (ChainAt.cons partMangrove10b14n661k26_26_12 (ChainAt.cons partMangrove10b14n661k26_26_13 (ChainAt.cons partMangrove10b14n661k26_26_14 (ChainAt.cons partMangrove10b14n661k26_26_15 (ChainAt.cons partMangrove10b14n661k26_26_16 (ChainAt.cons partMangrove10b14n661k26_26_17 (ChainAt.cons partMangrove10b14n661k26_26_18 (ChainAt.cons partMangrove10b14n661k26_26_19 (ChainAt.cons partMangrove10b14n661k26_26_20 (ChainAt.cons partMangrove10b14n661k26_26_21 (ChainAt.cons partMangrove10b14n661k26_26_22 (ChainAt.endAt partMangrove10b14n661k26_26_23)))))))))))))))))))))))

theorem tableMangrove10b14n661k26 : Table policyMangrove10b14n661k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b14n661k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
