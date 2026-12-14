module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 956 through 999 with witness sizes from 28 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo956k28 : Mid.Policy := ⟨956, 999, 8, 5, 8806, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo956k28_28_0 : entry policySolo956k28 28 29 254000 145447 2 1 = true := by decide +kernel

private theorem partSolo956k28_28_1 : entry policySolo956k28 28 29 145447 109408 3 1 = true := by decide +kernel

private theorem partSolo956k28_28_2 : entry policySolo956k28 28 29 109408 75800 4 998 = true := by decide +kernel

private theorem partSolo956k28_28_3 : entry policySolo956k28 28 29 75800 58975 5 998 = true := by decide +kernel

private theorem partSolo956k28_28_4 : entry policySolo956k28 28 29 58975 52900 5 998 = true := by decide +kernel

private theorem partSolo956k28_28_5 : entry policySolo956k28 28 29 52900 48448 6 998 = true := by decide +kernel

private theorem partSolo956k28_28_6 : entry policySolo956k28 28 29 48448 45517 5 0 = true := by decide +kernel

private theorem partSolo956k28_28_7 : entry policySolo956k28 28 29 45517 42039 5 0 = true := by decide +kernel

private theorem partSolo956k28_28_8 : entry policySolo956k28 28 29 42039 37843 5 0 = true := by decide +kernel

private theorem partSolo956k28_28_9 : entry policySolo956k28 28 29 37843 32509 5 0 = true := by decide +kernel

private theorem partSolo956k28_28_10 : entry policySolo956k28 28 29 32509 25276 5 0 = true := by decide +kernel

private theorem partSolo956k28_28_11 : entry policySolo956k28 28 29 25276 17201 4 0 = true := by decide +kernel

private theorem partSolo956k28_28_12 : entry policySolo956k28 28 29 17201 3387 4 0 = true := by decide +kernel

private theorem partSolo956k28_28_13 : entry policySolo956k28 28 29 3387 1223 1 1 = true := by decide +kernel

private theorem partSolo956k28_28_14 : entry policySolo956k28 28 29 1223 0 1 1 = true := by decide +kernel

theorem cSolo956k28_28 : Covers policySolo956k28 28 29 :=
  ChainAt.cons partSolo956k28_28_0 (ChainAt.cons partSolo956k28_28_1 (ChainAt.cons partSolo956k28_28_2 (ChainAt.cons partSolo956k28_28_3 (ChainAt.cons partSolo956k28_28_4 (ChainAt.cons partSolo956k28_28_5 (ChainAt.cons partSolo956k28_28_6 (ChainAt.cons partSolo956k28_28_7 (ChainAt.cons partSolo956k28_28_8 (ChainAt.cons partSolo956k28_28_9 (ChainAt.cons partSolo956k28_28_10 (ChainAt.cons partSolo956k28_28_11 (ChainAt.cons partSolo956k28_28_12 (ChainAt.cons partSolo956k28_28_13 (ChainAt.endAt partSolo956k28_28_14))))))))))))))

theorem tableSolo956k28 : Table policySolo956k28 28 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo956k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
