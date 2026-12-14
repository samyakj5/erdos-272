module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove13b14n661k25 : Mid.Policy := ⟨661, 689, 25, 15, 11860, 96545, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove13b14n661k25_25_0 : entry policyMangrove13b14n661k25 25 25 254000 196951 1 1 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_1 : entry policyMangrove13b14n661k25 25 25 196951 121338 2 1 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_2 : entry policyMangrove13b14n661k25 25 25 121338 90379 3 1 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_3 : entry policyMangrove13b14n661k25 25 25 90379 71684 3 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_4 : entry policyMangrove13b14n661k25 25 25 71684 56764 4 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_5 : entry policyMangrove13b14n661k25 25 25 56764 48717 5 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_6 : entry policyMangrove13b14n661k25 25 25 48717 44944 5 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_7 : entry policyMangrove13b14n661k25 25 25 44944 42802 5 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_8 : entry policyMangrove13b14n661k25 25 25 42802 41350 5 998 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_9 : entry policyMangrove13b14n661k25 25 25 41350 40271 5 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_10 : entry policyMangrove13b14n661k25 25 25 40271 38941 5 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_11 : entry policyMangrove13b14n661k25 25 25 38941 36925 5 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_12 : entry policyMangrove13b14n661k25 25 25 36925 34496 4 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_13 : entry policyMangrove13b14n661k25 25 25 34496 31256 4 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_14 : entry policyMangrove13b14n661k25 25 25 31256 26112 4 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_15 : entry policyMangrove13b14n661k25 25 25 26112 18104 4 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_16 : entry policyMangrove13b14n661k25 25 25 18104 7782 3 0 = true := by decide +kernel

private theorem partMangrove13b14n661k25_25_17 : entry policyMangrove13b14n661k25 25 25 7782 0 2 0 = true := by decide +kernel

theorem cMangrove13b14n661k25_25 : Covers policyMangrove13b14n661k25 25 25 :=
  ChainAt.cons partMangrove13b14n661k25_25_0 (ChainAt.cons partMangrove13b14n661k25_25_1 (ChainAt.cons partMangrove13b14n661k25_25_2 (ChainAt.cons partMangrove13b14n661k25_25_3 (ChainAt.cons partMangrove13b14n661k25_25_4 (ChainAt.cons partMangrove13b14n661k25_25_5 (ChainAt.cons partMangrove13b14n661k25_25_6 (ChainAt.cons partMangrove13b14n661k25_25_7 (ChainAt.cons partMangrove13b14n661k25_25_8 (ChainAt.cons partMangrove13b14n661k25_25_9 (ChainAt.cons partMangrove13b14n661k25_25_10 (ChainAt.cons partMangrove13b14n661k25_25_11 (ChainAt.cons partMangrove13b14n661k25_25_12 (ChainAt.cons partMangrove13b14n661k25_25_13 (ChainAt.cons partMangrove13b14n661k25_25_14 (ChainAt.cons partMangrove13b14n661k25_25_15 (ChainAt.cons partMangrove13b14n661k25_25_16 (ChainAt.endAt partMangrove13b14n661k25_25_17)))))))))))))))))

theorem tableMangrove13b14n661k25 : Table policyMangrove13b14n661k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove13b14n661k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
