module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 980 through 999 with witness sizes from 30 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo980k30 : Mid.Policy := ⟨980, 999, 8, 5, 8924, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo980k30_30_0 : entry policySolo980k30 30 32 254000 159141 2 1 = true := by decide +kernel

private theorem partSolo980k30_30_1 : entry policySolo980k30 30 32 159141 116988 3 1 = true := by decide +kernel

private theorem partSolo980k30_30_2 : entry policySolo980k30 30 32 116988 89894 4 1 = true := by decide +kernel

private theorem partSolo980k30_30_3 : entry policySolo980k30 30 32 89894 67289 5 998 = true := by decide +kernel

private theorem partSolo980k30_30_4 : entry policySolo980k30 30 32 67289 58320 5 0 = true := by decide +kernel

private theorem partSolo980k30_30_5 : entry policySolo980k30 30 32 58320 49258 5 0 = true := by decide +kernel

private theorem partSolo980k30_30_6 : entry policySolo980k30 30 32 49258 39914 5 0 = true := by decide +kernel

private theorem partSolo980k30_30_7 : entry policySolo980k30 30 32 39914 29353 5 0 = true := by decide +kernel

private theorem partSolo980k30_30_8 : entry policySolo980k30 30 32 29353 19056 4 0 = true := by decide +kernel

private theorem partSolo980k30_30_9 : entry policySolo980k30 30 32 19056 3699 4 0 = true := by decide +kernel

private theorem partSolo980k30_30_10 : entry policySolo980k30 30 32 3699 1966 1 1 = true := by decide +kernel

private theorem partSolo980k30_30_11 : entry policySolo980k30 30 32 1966 0 1 1 = true := by decide +kernel

theorem cSolo980k30_30 : Covers policySolo980k30 30 32 :=
  ChainAt.cons partSolo980k30_30_0 (ChainAt.cons partSolo980k30_30_1 (ChainAt.cons partSolo980k30_30_2 (ChainAt.cons partSolo980k30_30_3 (ChainAt.cons partSolo980k30_30_4 (ChainAt.cons partSolo980k30_30_5 (ChainAt.cons partSolo980k30_30_6 (ChainAt.cons partSolo980k30_30_7 (ChainAt.cons partSolo980k30_30_8 (ChainAt.cons partSolo980k30_30_9 (ChainAt.cons partSolo980k30_30_10 (ChainAt.endAt partSolo980k30_30_11)))))))))))

theorem tableSolo980k30 : Table policySolo980k30 30 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo980k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
