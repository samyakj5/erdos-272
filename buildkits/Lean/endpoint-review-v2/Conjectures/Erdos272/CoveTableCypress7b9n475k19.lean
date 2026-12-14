module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 475 through 499 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress7b9n475k19 : Mid.Policy := ⟨475, 499, 19, 10, 14040, 91402, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress7b9n475k19_19_0 : entry policyCypress7b9n475k19 19 19 254000 83335 1 1 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_1 : entry policyCypress7b9n475k19 19 19 83335 53590 2 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_2 : entry policyCypress7b9n475k19 19 19 53590 44974 2 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_3 : entry policyCypress7b9n475k19 19 19 44974 36041 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_4 : entry policyCypress7b9n475k19 19 19 36041 31884 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_5 : entry policyCypress7b9n475k19 19 19 31884 28717 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_6 : entry policyCypress7b9n475k19 19 19 28717 27264 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_7 : entry policyCypress7b9n475k19 19 19 27264 25285 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_8 : entry policyCypress7b9n475k19 19 19 25285 23386 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_9 : entry policyCypress7b9n475k19 19 19 23386 21889 3 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_10 : entry policyCypress7b9n475k19 19 19 21889 19961 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_11 : entry policyCypress7b9n475k19 19 19 19961 18684 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_12 : entry policyCypress7b9n475k19 19 19 18684 16575 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_13 : entry policyCypress7b9n475k19 19 19 16575 14978 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_14 : entry policyCypress7b9n475k19 19 19 14978 13766 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_15 : entry policyCypress7b9n475k19 19 19 13766 11830 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_16 : entry policyCypress7b9n475k19 19 19 11830 9187 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_17 : entry policyCypress7b9n475k19 19 19 9187 5503 4 998 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_18 : entry policyCypress7b9n475k19 19 19 5503 1944 2 0 = true := by decide +kernel

private theorem partCypress7b9n475k19_19_19 : entry policyCypress7b9n475k19 19 19 1944 0 1 1 = true := by decide +kernel

theorem cCypress7b9n475k19_19 : Covers policyCypress7b9n475k19 19 19 :=
  ChainAt.cons partCypress7b9n475k19_19_0 (ChainAt.cons partCypress7b9n475k19_19_1 (ChainAt.cons partCypress7b9n475k19_19_2 (ChainAt.cons partCypress7b9n475k19_19_3 (ChainAt.cons partCypress7b9n475k19_19_4 (ChainAt.cons partCypress7b9n475k19_19_5 (ChainAt.cons partCypress7b9n475k19_19_6 (ChainAt.cons partCypress7b9n475k19_19_7 (ChainAt.cons partCypress7b9n475k19_19_8 (ChainAt.cons partCypress7b9n475k19_19_9 (ChainAt.cons partCypress7b9n475k19_19_10 (ChainAt.cons partCypress7b9n475k19_19_11 (ChainAt.cons partCypress7b9n475k19_19_12 (ChainAt.cons partCypress7b9n475k19_19_13 (ChainAt.cons partCypress7b9n475k19_19_14 (ChainAt.cons partCypress7b9n475k19_19_15 (ChainAt.cons partCypress7b9n475k19_19_16 (ChainAt.cons partCypress7b9n475k19_19_17 (ChainAt.cons partCypress7b9n475k19_19_18 (ChainAt.endAt partCypress7b9n475k19_19_19)))))))))))))))))))

theorem tableCypress7b9n475k19 : Table policyCypress7b9n475k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress7b9n475k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
