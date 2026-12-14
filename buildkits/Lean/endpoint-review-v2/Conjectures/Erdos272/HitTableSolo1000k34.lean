module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 34 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k34 : Mid.Policy := ⟨1000, 1099, 8, 5, 9807, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo1000k34_34_0 : entry policySolo1000k34 34 39 254000 191242 3 1 = true := by decide +kernel

private theorem partSolo1000k34_34_1 : entry policySolo1000k34 34 39 191242 147872 5 1 = true := by decide +kernel

private theorem partSolo1000k34_34_2 : entry policySolo1000k34 34 39 147872 130581 6 0 = true := by decide +kernel

private theorem partSolo1000k34_34_3 : entry policySolo1000k34 34 39 130581 120503 6 0 = true := by decide +kernel

private theorem partSolo1000k34_34_4 : entry policySolo1000k34 34 39 120503 106593 6 0 = true := by decide +kernel

private theorem partSolo1000k34_34_5 : entry policySolo1000k34 34 39 106593 93716 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_6 : entry policySolo1000k34 34 39 93716 82344 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_7 : entry policySolo1000k34 34 39 82344 72027 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_8 : entry policySolo1000k34 34 39 72027 62662 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_9 : entry policySolo1000k34 34 39 62662 53996 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_10 : entry policySolo1000k34 34 39 53996 45523 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_11 : entry policySolo1000k34 34 39 45523 36639 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_12 : entry policySolo1000k34 34 39 36639 26958 5 0 = true := by decide +kernel

private theorem partSolo1000k34_34_13 : entry policySolo1000k34 34 39 26958 17857 4 0 = true := by decide +kernel

private theorem partSolo1000k34_34_14 : entry policySolo1000k34 34 39 17857 4682 4 0 = true := by decide +kernel

private theorem partSolo1000k34_34_15 : entry policySolo1000k34 34 39 4682 0 2 0 = true := by decide +kernel

theorem cSolo1000k34_34 : Covers policySolo1000k34 34 39 :=
  ChainAt.cons partSolo1000k34_34_0 (ChainAt.cons partSolo1000k34_34_1 (ChainAt.cons partSolo1000k34_34_2 (ChainAt.cons partSolo1000k34_34_3 (ChainAt.cons partSolo1000k34_34_4 (ChainAt.cons partSolo1000k34_34_5 (ChainAt.cons partSolo1000k34_34_6 (ChainAt.cons partSolo1000k34_34_7 (ChainAt.cons partSolo1000k34_34_8 (ChainAt.cons partSolo1000k34_34_9 (ChainAt.cons partSolo1000k34_34_10 (ChainAt.cons partSolo1000k34_34_11 (ChainAt.cons partSolo1000k34_34_12 (ChainAt.cons partSolo1000k34_34_13 (ChainAt.cons partSolo1000k34_34_14 (ChainAt.endAt partSolo1000k34_34_15)))))))))))))))

theorem tableSolo1000k34 : Table policySolo1000k34 34 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo1000k34_34⟩

end Conjectures.Erdos272.ShortBound.HitCheck
