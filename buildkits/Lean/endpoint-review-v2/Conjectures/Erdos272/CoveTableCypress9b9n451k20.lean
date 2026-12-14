module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 451 through 451 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n451k20 : Mid.Policy := ⟨451, 451, 20, 10, 14822, 94686, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress9b9n451k20_20_0 : entry policyCypress9b9n451k20 20 20 254000 91567 1 1 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_1 : entry policyCypress9b9n451k20 20 20 91567 58012 2 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_2 : entry policyCypress9b9n451k20 20 20 58012 48545 2 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_3 : entry policyCypress9b9n451k20 20 20 48545 38878 3 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_4 : entry policyCypress9b9n451k20 20 20 38878 33494 3 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_5 : entry policyCypress9b9n451k20 20 20 33494 30030 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_6 : entry policyCypress9b9n451k20 20 20 30030 27099 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_7 : entry policyCypress9b9n451k20 20 20 27099 24364 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_8 : entry policyCypress9b9n451k20 20 20 24364 22615 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_9 : entry policyCypress9b9n451k20 20 20 22615 20399 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_10 : entry policyCypress9b9n451k20 20 20 20399 18887 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_11 : entry policyCypress9b9n451k20 20 20 18887 17963 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_12 : entry policyCypress9b9n451k20 20 20 17963 17324 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_13 : entry policyCypress9b9n451k20 20 20 17324 16929 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_14 : entry policyCypress9b9n451k20 20 20 16929 16692 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_15 : entry policyCypress9b9n451k20 20 20 16692 16474 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_16 : entry policyCypress9b9n451k20 20 20 16474 16328 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_17 : entry policyCypress9b9n451k20 20 20 16328 15218 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_18 : entry policyCypress9b9n451k20 20 20 15218 14459 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_19 : entry policyCypress9b9n451k20 20 20 14459 13902 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_20 : entry policyCypress9b9n451k20 20 20 13902 12390 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_21 : entry policyCypress9b9n451k20 20 20 12390 11115 4 998 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_22 : entry policyCypress9b9n451k20 20 20 11115 9427 3 0 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_23 : entry policyCypress9b9n451k20 20 20 9427 5151 3 0 = true := by decide +kernel

private theorem partCypress9b9n451k20_20_24 : entry policyCypress9b9n451k20 20 20 5151 0 2 0 = true := by decide +kernel

theorem cCypress9b9n451k20_20 : Covers policyCypress9b9n451k20 20 20 :=
  ChainAt.cons partCypress9b9n451k20_20_0 (ChainAt.cons partCypress9b9n451k20_20_1 (ChainAt.cons partCypress9b9n451k20_20_2 (ChainAt.cons partCypress9b9n451k20_20_3 (ChainAt.cons partCypress9b9n451k20_20_4 (ChainAt.cons partCypress9b9n451k20_20_5 (ChainAt.cons partCypress9b9n451k20_20_6 (ChainAt.cons partCypress9b9n451k20_20_7 (ChainAt.cons partCypress9b9n451k20_20_8 (ChainAt.cons partCypress9b9n451k20_20_9 (ChainAt.cons partCypress9b9n451k20_20_10 (ChainAt.cons partCypress9b9n451k20_20_11 (ChainAt.cons partCypress9b9n451k20_20_12 (ChainAt.cons partCypress9b9n451k20_20_13 (ChainAt.cons partCypress9b9n451k20_20_14 (ChainAt.cons partCypress9b9n451k20_20_15 (ChainAt.cons partCypress9b9n451k20_20_16 (ChainAt.cons partCypress9b9n451k20_20_17 (ChainAt.cons partCypress9b9n451k20_20_18 (ChainAt.cons partCypress9b9n451k20_20_19 (ChainAt.cons partCypress9b9n451k20_20_20 (ChainAt.cons partCypress9b9n451k20_20_21 (ChainAt.cons partCypress9b9n451k20_20_22 (ChainAt.cons partCypress9b9n451k20_20_23 (ChainAt.endAt partCypress9b9n451k20_20_24))))))))))))))))))))))))

theorem tableCypress9b9n451k20 : Table policyCypress9b9n451k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n451k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
