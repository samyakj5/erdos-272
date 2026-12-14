module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 463 through 474 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress8b9n463k20 : Mid.Policy := ⟨463, 474, 20, 10, 14558, 93057, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress8b9n463k20_20_0 : entry policyCypress8b9n463k20 20 20 254000 88369 1 1 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_1 : entry policyCypress8b9n463k20 20 20 88369 55961 2 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_2 : entry policyCypress8b9n463k20 20 20 55961 46851 2 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_3 : entry policyCypress8b9n463k20 20 20 46851 37592 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_4 : entry policyCypress8b9n463k20 20 20 37592 32238 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_5 : entry policyCypress8b9n463k20 20 20 32238 29997 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_6 : entry policyCypress8b9n463k20 20 20 29997 27760 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_7 : entry policyCypress8b9n463k20 20 20 27760 25320 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_8 : entry policyCypress8b9n463k20 20 20 25320 22802 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_9 : entry policyCypress8b9n463k20 20 20 22802 21183 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_10 : entry policyCypress8b9n463k20 20 20 21183 18980 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_11 : entry policyCypress8b9n463k20 20 20 18980 17475 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_12 : entry policyCypress8b9n463k20 20 20 17475 16418 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_13 : entry policyCypress8b9n463k20 20 20 16418 15739 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_14 : entry policyCypress8b9n463k20 20 20 15739 15258 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_15 : entry policyCypress8b9n463k20 20 20 15258 13915 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_16 : entry policyCypress8b9n463k20 20 20 13915 12903 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_17 : entry policyCypress8b9n463k20 20 20 12903 11071 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_18 : entry policyCypress8b9n463k20 20 20 11071 8341 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_19 : entry policyCypress8b9n463k20 20 20 8341 3891 3 0 = true := by decide +kernel

private theorem partCypress8b9n463k20_20_20 : entry policyCypress8b9n463k20 20 20 3891 0 2 0 = true := by decide +kernel

theorem cCypress8b9n463k20_20 : Covers policyCypress8b9n463k20 20 20 :=
  ChainAt.cons partCypress8b9n463k20_20_0 (ChainAt.cons partCypress8b9n463k20_20_1 (ChainAt.cons partCypress8b9n463k20_20_2 (ChainAt.cons partCypress8b9n463k20_20_3 (ChainAt.cons partCypress8b9n463k20_20_4 (ChainAt.cons partCypress8b9n463k20_20_5 (ChainAt.cons partCypress8b9n463k20_20_6 (ChainAt.cons partCypress8b9n463k20_20_7 (ChainAt.cons partCypress8b9n463k20_20_8 (ChainAt.cons partCypress8b9n463k20_20_9 (ChainAt.cons partCypress8b9n463k20_20_10 (ChainAt.cons partCypress8b9n463k20_20_11 (ChainAt.cons partCypress8b9n463k20_20_12 (ChainAt.cons partCypress8b9n463k20_20_13 (ChainAt.cons partCypress8b9n463k20_20_14 (ChainAt.cons partCypress8b9n463k20_20_15 (ChainAt.cons partCypress8b9n463k20_20_16 (ChainAt.cons partCypress8b9n463k20_20_17 (ChainAt.cons partCypress8b9n463k20_20_18 (ChainAt.cons partCypress8b9n463k20_20_19 (ChainAt.endAt partCypress8b9n463k20_20_20))))))))))))))))))))

theorem tableCypress8b9n463k20 : Table policyCypress8b9n463k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress8b9n463k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
