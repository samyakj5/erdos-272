module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 9 and 9 and an avoider of size at least 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k9v19_0 : entry 400 449 20 10460 90816 9 9 19 254000 159144 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_1 : entry 400 449 20 10460 90816 9 9 19 159144 102774 1 2 800358 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_2 : entry 400 449 20 10460 90816 9 9 19 102774 67578 1 3 643668 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_3 : entry 400 449 20 10460 90816 9 9 19 67578 46386 1 4 522416 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_4 : entry 400 449 20 10460 90816 9 9 19 46386 33713 1 4 433249 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_5 : entry 400 449 20 10460 90816 9 9 19 33713 20562 2 5 369723 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_6 : entry 400 449 20 10460 90816 9 9 19 20562 4670 2 5 289290 0 1000000 = true := by
  decide +kernel

private theorem partMini400k9v19_7 : entry 400 449 20 10460 90816 9 9 19 4670 0 3 6 139175 0 1000000 = true := by
  decide +kernel

theorem coverMini400k9v19 : Covers 400 449 20 10460 90816 9 9 19 :=
  ChainAt.cons partMini400k9v19_0 (ChainAt.cons partMini400k9v19_1 (ChainAt.cons partMini400k9v19_2 (ChainAt.cons partMini400k9v19_3 (ChainAt.cons partMini400k9v19_4 (ChainAt.cons partMini400k9v19_5 (ChainAt.cons partMini400k9v19_6 (ChainAt.endAt partMini400k9v19_7)))))))


private theorem gainMini400k9v19 : WorstPoint.Gram.checkGain false 9 13850 400 50 = true := by
  decide +kernel

private theorem tollMini400k9v19 : PairRay.CrestPrime.toll 400 449 9 449 ≤ 10460*400 := by
  decide +kernel

theorem rangeMini400k9v19 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 9 ≤ Y.card) (hY : Y.card ≤ 9) (hb : 19 ≤ B.card) (hB : B.card ≤ 20) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=9) (H:=9) (p:=10460) (L:=90816) (m:=20) (v:=19) (P:=13850)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k9v19 (by decide) gainMini400k9v19
    (by decide) (by decide) coverMini400k9v19

end Conjectures.Erdos272.ShortBound.Glen
