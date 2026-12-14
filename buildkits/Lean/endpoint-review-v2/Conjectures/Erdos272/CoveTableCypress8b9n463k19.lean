module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 463 through 474 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress8b9n463k19 : Mid.Policy := ⟨463, 474, 19, 10, 14246, 92959, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partCypress8b9n463k19_19_0 : entry policyCypress8b9n463k19 19 19 254000 86307 1 1 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_1 : entry policyCypress8b9n463k19 19 19 86307 54965 2 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_2 : entry policyCypress8b9n463k19 19 19 54965 45679 2 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_3 : entry policyCypress8b9n463k19 19 19 45679 36706 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_4 : entry policyCypress8b9n463k19 19 19 36706 32668 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_5 : entry policyCypress8b9n463k19 19 19 32668 29544 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_6 : entry policyCypress8b9n463k19 19 19 29544 28171 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_7 : entry policyCypress8b9n463k19 19 19 28171 26192 3 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_8 : entry policyCypress8b9n463k19 19 19 26192 24268 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_9 : entry policyCypress8b9n463k19 19 19 24268 21980 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_10 : entry policyCypress8b9n463k19 19 19 21980 20379 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_11 : entry policyCypress8b9n463k19 19 19 20379 18155 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_12 : entry policyCypress8b9n463k19 19 19 18155 16547 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_13 : entry policyCypress8b9n463k19 19 19 16547 15312 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_14 : entry policyCypress8b9n463k19 19 19 15312 14407 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_15 : entry policyCypress8b9n463k19 19 19 14407 12686 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_16 : entry policyCypress8b9n463k19 19 19 12686 11313 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_17 : entry policyCypress8b9n463k19 19 19 11313 9013 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_18 : entry policyCypress8b9n463k19 19 19 9013 5634 4 998 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_19 : entry policyCypress8b9n463k19 19 19 5634 609 2 0 = true := by decide +kernel

private theorem partCypress8b9n463k19_19_20 : entry policyCypress8b9n463k19 19 19 609 0 1 1 = true := by decide +kernel

theorem cCypress8b9n463k19_19 : Covers policyCypress8b9n463k19 19 19 :=
  ChainAt.cons partCypress8b9n463k19_19_0 (ChainAt.cons partCypress8b9n463k19_19_1 (ChainAt.cons partCypress8b9n463k19_19_2 (ChainAt.cons partCypress8b9n463k19_19_3 (ChainAt.cons partCypress8b9n463k19_19_4 (ChainAt.cons partCypress8b9n463k19_19_5 (ChainAt.cons partCypress8b9n463k19_19_6 (ChainAt.cons partCypress8b9n463k19_19_7 (ChainAt.cons partCypress8b9n463k19_19_8 (ChainAt.cons partCypress8b9n463k19_19_9 (ChainAt.cons partCypress8b9n463k19_19_10 (ChainAt.cons partCypress8b9n463k19_19_11 (ChainAt.cons partCypress8b9n463k19_19_12 (ChainAt.cons partCypress8b9n463k19_19_13 (ChainAt.cons partCypress8b9n463k19_19_14 (ChainAt.cons partCypress8b9n463k19_19_15 (ChainAt.cons partCypress8b9n463k19_19_16 (ChainAt.cons partCypress8b9n463k19_19_17 (ChainAt.cons partCypress8b9n463k19_19_18 (ChainAt.cons partCypress8b9n463k19_19_19 (ChainAt.endAt partCypress8b9n463k19_19_20))))))))))))))))))))

theorem tableCypress8b9n463k19 : Table policyCypress8b9n463k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress8b9n463k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
