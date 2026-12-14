module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k25 : Mid.Policy := ⟨900, 999, 8, 5, 8962, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo900k25_25_0 : entry policySolo900k25 25 25 254000 162056 1 1 = true := by decide +kernel

private theorem partSolo900k25_25_1 : entry policySolo900k25 25 25 162056 103327 2 1 = true := by decide +kernel

private theorem partSolo900k25_25_2 : entry policySolo900k25 25 25 103327 83159 2 998 = true := by decide +kernel

private theorem partSolo900k25_25_3 : entry policySolo900k25 25 25 83159 57861 3 998 = true := by decide +kernel

private theorem partSolo900k25_25_4 : entry policySolo900k25 25 25 57861 41460 4 998 = true := by decide +kernel

private theorem partSolo900k25_25_5 : entry policySolo900k25 25 25 41460 32273 5 998 = true := by decide +kernel

private theorem partSolo900k25_25_6 : entry policySolo900k25 25 25 32273 26477 5 998 = true := by decide +kernel

private theorem partSolo900k25_25_7 : entry policySolo900k25 25 25 26477 22392 5 998 = true := by decide +kernel

private theorem partSolo900k25_25_8 : entry policySolo900k25 25 25 22392 19371 5 998 = true := by decide +kernel

private theorem partSolo900k25_25_9 : entry policySolo900k25 25 25 19371 15880 4 0 = true := by decide +kernel

private theorem partSolo900k25_25_10 : entry policySolo900k25 25 25 15880 8788 4 0 = true := by decide +kernel

private theorem partSolo900k25_25_11 : entry policySolo900k25 25 25 8788 0 3 0 = true := by decide +kernel

theorem cSolo900k25_25 : Covers policySolo900k25 25 25 :=
  ChainAt.cons partSolo900k25_25_0 (ChainAt.cons partSolo900k25_25_1 (ChainAt.cons partSolo900k25_25_2 (ChainAt.cons partSolo900k25_25_3 (ChainAt.cons partSolo900k25_25_4 (ChainAt.cons partSolo900k25_25_5 (ChainAt.cons partSolo900k25_25_6 (ChainAt.cons partSolo900k25_25_7 (ChainAt.cons partSolo900k25_25_8 (ChainAt.cons partSolo900k25_25_9 (ChainAt.cons partSolo900k25_25_10 (ChainAt.endAt partSolo900k25_25_11)))))))))))

theorem tableSolo900k25 : Table policySolo900k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
