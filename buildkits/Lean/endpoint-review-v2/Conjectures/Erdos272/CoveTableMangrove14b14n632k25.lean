module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 646 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove14b14n632k25 : Mid.Policy := ⟨632, 646, 25, 15, 12297, 98215, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove14b14n632k25_25_0 : entry policyMangrove14b14n632k25 25 25 254000 208748 1 1 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_1 : entry policyMangrove14b14n632k25 25 25 208748 130064 2 1 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_2 : entry policyMangrove14b14n632k25 25 25 130064 107024 3 1 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_3 : entry policyMangrove14b14n632k25 25 25 107024 80843 3 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_4 : entry policyMangrove14b14n632k25 25 25 80843 63463 4 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_5 : entry policyMangrove14b14n632k25 25 25 63463 56759 4 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_6 : entry policyMangrove14b14n632k25 25 25 56759 51470 5 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_7 : entry policyMangrove14b14n632k25 25 25 51470 49224 5 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_8 : entry policyMangrove14b14n632k25 25 25 49224 47770 5 998 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_9 : entry policyMangrove14b14n632k25 25 25 47770 46722 5 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_10 : entry policyMangrove14b14n632k25 25 25 46722 45041 5 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_11 : entry policyMangrove14b14n632k25 25 25 45041 43179 5 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_12 : entry policyMangrove14b14n632k25 25 25 43179 41394 4 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_13 : entry policyMangrove14b14n632k25 25 25 41394 38370 5 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_14 : entry policyMangrove14b14n632k25 25 25 38370 34714 4 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_15 : entry policyMangrove14b14n632k25 25 25 34714 29308 4 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_16 : entry policyMangrove14b14n632k25 25 25 29308 21310 4 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_17 : entry policyMangrove14b14n632k25 25 25 21310 12122 3 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_18 : entry policyMangrove14b14n632k25 25 25 12122 2383 2 0 = true := by decide +kernel

private theorem partMangrove14b14n632k25_25_19 : entry policyMangrove14b14n632k25 25 25 2383 0 1 1 = true := by decide +kernel

theorem cMangrove14b14n632k25_25 : Covers policyMangrove14b14n632k25 25 25 :=
  ChainAt.cons partMangrove14b14n632k25_25_0 (ChainAt.cons partMangrove14b14n632k25_25_1 (ChainAt.cons partMangrove14b14n632k25_25_2 (ChainAt.cons partMangrove14b14n632k25_25_3 (ChainAt.cons partMangrove14b14n632k25_25_4 (ChainAt.cons partMangrove14b14n632k25_25_5 (ChainAt.cons partMangrove14b14n632k25_25_6 (ChainAt.cons partMangrove14b14n632k25_25_7 (ChainAt.cons partMangrove14b14n632k25_25_8 (ChainAt.cons partMangrove14b14n632k25_25_9 (ChainAt.cons partMangrove14b14n632k25_25_10 (ChainAt.cons partMangrove14b14n632k25_25_11 (ChainAt.cons partMangrove14b14n632k25_25_12 (ChainAt.cons partMangrove14b14n632k25_25_13 (ChainAt.cons partMangrove14b14n632k25_25_14 (ChainAt.cons partMangrove14b14n632k25_25_15 (ChainAt.cons partMangrove14b14n632k25_25_16 (ChainAt.cons partMangrove14b14n632k25_25_17 (ChainAt.cons partMangrove14b14n632k25_25_18 (ChainAt.endAt partMangrove14b14n632k25_25_19)))))))))))))))))))

theorem tableMangrove14b14n632k25 : Table policyMangrove14b14n632k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove14b14n632k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
