module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1393 through 1499 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1393k25 : Mid.Policy := ⟨1393, 1499, 0, 0, 12946, 95658, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1393k25 : WorstPoint.checkGains 25 63110 1393 107 = true := by decide +kernel

private theorem partBoth1393k25_25_0 : entry policyBoth1393k25 25 25 254000 182356 2 1 = true := by decide +kernel

private theorem partBoth1393k25_25_1 : entry policyBoth1393k25 25 25 182356 129491 3 1 = true := by decide +kernel

private theorem partBoth1393k25_25_2 : entry policyBoth1393k25 25 25 129491 104291 4 1 = true := by decide +kernel

private theorem partBoth1393k25_25_3 : entry policyBoth1393k25 25 25 104291 77396 5 1 = true := by decide +kernel

private theorem partBoth1393k25_25_4 : entry policyBoth1393k25 25 25 77396 66515 5 1 = true := by decide +kernel

private theorem partBoth1393k25_25_5 : entry policyBoth1393k25 25 25 66515 58573 6 1 = true := by decide +kernel

private theorem partBoth1393k25_25_6 : entry policyBoth1393k25 25 25 58573 54176 6 1 = true := by decide +kernel

private theorem partBoth1393k25_25_7 : entry policyBoth1393k25 25 25 54176 51588 6 1 = true := by decide +kernel

private theorem partBoth1393k25_25_8 : entry policyBoth1393k25 25 25 51588 50046 6 1 = true := by decide +kernel

private theorem partBoth1393k25_25_9 : entry policyBoth1393k25 25 25 50046 49004 6 1 = true := by decide +kernel

private theorem partBoth1393k25_25_10 : entry policyBoth1393k25 25 25 49004 48282 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_11 : entry policyBoth1393k25 25 25 48282 47023 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_12 : entry policyBoth1393k25 25 25 47023 45073 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_13 : entry policyBoth1393k25 25 25 45073 41804 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_14 : entry policyBoth1393k25 25 25 41804 36379 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_15 : entry policyBoth1393k25 25 25 36379 27089 5 0 = true := by decide +kernel

private theorem partBoth1393k25_25_16 : entry policyBoth1393k25 25 25 27089 12408 4 0 = true := by decide +kernel

private theorem partBoth1393k25_25_17 : entry policyBoth1393k25 25 25 12408 0 2 0 = true := by decide +kernel

theorem cBoth1393k25_25 : Covers policyBoth1393k25 25 25 :=
  ChainAt.cons partBoth1393k25_25_0 (ChainAt.cons partBoth1393k25_25_1 (ChainAt.cons partBoth1393k25_25_2 (ChainAt.cons partBoth1393k25_25_3 (ChainAt.cons partBoth1393k25_25_4 (ChainAt.cons partBoth1393k25_25_5 (ChainAt.cons partBoth1393k25_25_6 (ChainAt.cons partBoth1393k25_25_7 (ChainAt.cons partBoth1393k25_25_8 (ChainAt.cons partBoth1393k25_25_9 (ChainAt.cons partBoth1393k25_25_10 (ChainAt.cons partBoth1393k25_25_11 (ChainAt.cons partBoth1393k25_25_12 (ChainAt.cons partBoth1393k25_25_13 (ChainAt.cons partBoth1393k25_25_14 (ChainAt.cons partBoth1393k25_25_15 (ChainAt.cons partBoth1393k25_25_16 (ChainAt.endAt partBoth1393k25_25_17)))))))))))))))))

theorem tableBoth1393k25 : Table policyBoth1393k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1393k25_25⟩

end Conjectures.Erdos272.ShortBound.Reach
