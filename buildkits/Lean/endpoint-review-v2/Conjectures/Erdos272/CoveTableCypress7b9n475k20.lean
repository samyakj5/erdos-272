module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 475 through 499 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress7b9n475k20 : Mid.Policy := ⟨475, 499, 20, 10, 14350, 91520, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress7b9n475k20_20_0 : entry policyCypress7b9n475k20 20 20 254000 85323 1 1 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_1 : entry policyCypress7b9n475k20 20 20 85323 54274 2 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_2 : entry policyCypress7b9n475k20 20 20 54274 45364 2 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_3 : entry policyCypress7b9n475k20 20 20 45364 36488 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_4 : entry policyCypress7b9n475k20 20 20 36488 31305 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_5 : entry policyCypress7b9n475k20 20 20 31305 29009 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_6 : entry policyCypress7b9n475k20 20 20 29009 26745 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_7 : entry policyCypress7b9n475k20 20 20 26745 24500 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_8 : entry policyCypress7b9n475k20 20 20 24500 22088 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_9 : entry policyCypress7b9n475k20 20 20 22088 20458 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_10 : entry policyCypress7b9n475k20 20 20 20458 18290 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_11 : entry policyCypress7b9n475k20 20 20 18290 16714 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_12 : entry policyCypress7b9n475k20 20 20 16714 15597 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_13 : entry policyCypress7b9n475k20 20 20 15597 14827 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_14 : entry policyCypress7b9n475k20 20 20 14827 14274 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_15 : entry policyCypress7b9n475k20 20 20 14274 12824 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_16 : entry policyCypress7b9n475k20 20 20 12824 10685 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_17 : entry policyCypress7b9n475k20 20 20 10685 7714 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_18 : entry policyCypress7b9n475k20 20 20 7714 3774 3 0 = true := by decide +kernel

private theorem partCypress7b9n475k20_20_19 : entry policyCypress7b9n475k20 20 20 3774 0 2 0 = true := by decide +kernel

theorem cCypress7b9n475k20_20 : Covers policyCypress7b9n475k20 20 20 :=
  ChainAt.cons partCypress7b9n475k20_20_0 (ChainAt.cons partCypress7b9n475k20_20_1 (ChainAt.cons partCypress7b9n475k20_20_2 (ChainAt.cons partCypress7b9n475k20_20_3 (ChainAt.cons partCypress7b9n475k20_20_4 (ChainAt.cons partCypress7b9n475k20_20_5 (ChainAt.cons partCypress7b9n475k20_20_6 (ChainAt.cons partCypress7b9n475k20_20_7 (ChainAt.cons partCypress7b9n475k20_20_8 (ChainAt.cons partCypress7b9n475k20_20_9 (ChainAt.cons partCypress7b9n475k20_20_10 (ChainAt.cons partCypress7b9n475k20_20_11 (ChainAt.cons partCypress7b9n475k20_20_12 (ChainAt.cons partCypress7b9n475k20_20_13 (ChainAt.cons partCypress7b9n475k20_20_14 (ChainAt.cons partCypress7b9n475k20_20_15 (ChainAt.cons partCypress7b9n475k20_20_16 (ChainAt.cons partCypress7b9n475k20_20_17 (ChainAt.cons partCypress7b9n475k20_20_18 (ChainAt.endAt partCypress7b9n475k20_20_19)))))))))))))))))))

theorem tableCypress7b9n475k20 : Table policyCypress7b9n475k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress7b9n475k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
