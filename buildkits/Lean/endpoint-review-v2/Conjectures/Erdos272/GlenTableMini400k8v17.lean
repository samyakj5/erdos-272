module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 8 and 8 and an avoider of size at least 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k8v17_0 : entry 400 449 20 9216 89231 8 8 17 254000 154767 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_1 : entry 400 449 20 9216 89231 8 8 17 154767 91289 1 2 789309 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_2 : entry 400 449 20 9216 89231 8 8 17 91289 56169 1 3 606782 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_3 : entry 400 449 20 9216 89231 8 8 17 56169 36463 1 4 476501 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_4 : entry 400 449 20 9216 89231 8 8 17 36463 23400 1 4 384406 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_5 : entry 400 449 20 9216 89231 8 8 17 23400 7248 2 4 308442 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v17_6 : entry 400 449 20 9216 89231 8 8 17 7248 0 2 5 172771 0 1000000 = true := by
  decide +kernel

theorem coverMini400k8v17 : Covers 400 449 20 9216 89231 8 8 17 :=
  ChainAt.cons partMini400k8v17_0 (ChainAt.cons partMini400k8v17_1 (ChainAt.cons partMini400k8v17_2 (ChainAt.cons partMini400k8v17_3 (ChainAt.cons partMini400k8v17_4 (ChainAt.cons partMini400k8v17_5 (ChainAt.endAt partMini400k8v17_6))))))


private theorem gainMini400k8v17 : WorstPoint.Gram.checkGain false 8 11004 400 50 = true := by
  decide +kernel

private theorem tollMini400k8v17 : PairRay.CrestPrime.toll 400 449 8 449 ≤ 9216*400 := by
  decide +kernel

theorem rangeMini400k8v17 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 17 ≤ B.card) (hB : B.card ≤ 20) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=8) (H:=8) (p:=9216) (L:=89231) (m:=20) (v:=17) (P:=11004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k8v17 (by decide) gainMini400k8v17
    (by decide) (by decide) coverMini400k8v17

end Conjectures.Erdos272.ShortBound.Glen
