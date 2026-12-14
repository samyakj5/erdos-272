module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 8 and 8 and an avoider of size at least 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k8v37_0 : entry 400 449 39 9216 89231 8 8 37 254000 124926 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_1 : entry 400 449 39 9216 89231 8 8 37 124926 74842 1 4 709398 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_2 : entry 400 449 39 9216 89231 8 8 37 74842 57200 1 5 549646 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_3 : entry 400 449 39 9216 89231 8 8 37 57200 51813 2 6 480831 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_4 : entry 400 449 39 9216 89231 8 8 37 51813 44869 2 6 457750 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_5 : entry 400 449 39 9216 89231 8 8 37 44869 36698 2 7 426147 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_6 : entry 400 449 39 9216 89231 8 8 37 36698 27372 2 7 385635 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_7 : entry 400 449 39 9216 89231 8 8 37 27372 16805 2 7 333390 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_8 : entry 400 449 39 9216 89231 8 8 37 16805 4684 2 7 261769 0 1000000 = true := by
  decide +kernel

private theorem partMini400k8v37_9 : entry 400 449 39 9216 89231 8 8 37 4684 0 3 8 139380 0 1000000 = true := by
  decide +kernel

theorem coverMini400k8v37 : Covers 400 449 39 9216 89231 8 8 37 :=
  ChainAt.cons partMini400k8v37_0 (ChainAt.cons partMini400k8v37_1 (ChainAt.cons partMini400k8v37_2 (ChainAt.cons partMini400k8v37_3 (ChainAt.cons partMini400k8v37_4 (ChainAt.cons partMini400k8v37_5 (ChainAt.cons partMini400k8v37_6 (ChainAt.cons partMini400k8v37_7 (ChainAt.cons partMini400k8v37_8 (ChainAt.endAt partMini400k8v37_9)))))))))


private theorem gainMini400k8v37 : WorstPoint.Gram.checkGain false 8 11004 400 50 = true := by
  decide +kernel

private theorem tollMini400k8v37 : PairRay.CrestPrime.toll 400 449 8 449 ≤ 9216*400 := by
  decide +kernel

theorem rangeMini400k8v37 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 37 ≤ B.card) (hB : B.card ≤ 39) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=8) (H:=8) (p:=9216) (L:=89231) (m:=39) (v:=37) (P:=11004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k8v37 (by decide) gainMini400k8v37
    (by decide) (by decide) coverMini400k8v37

end Conjectures.Erdos272.ShortBound.Glen
