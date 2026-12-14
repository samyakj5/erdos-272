module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 9 and 9 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k9v40_0 : entry 407 449 44 10196 90816 9 9 40 254000 142850 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_1 : entry 407 449 44 10196 90816 9 9 40 142850 95646 1 4 758411 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_2 : entry 407 449 44 10196 90816 9 9 40 95646 76741 1 6 621034 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_3 : entry 407 449 44 10196 90816 9 9 40 76741 68573 2 7 556544 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_4 : entry 407 449 44 10196 90816 9 9 40 68573 59701 2 7 526229 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_5 : entry 407 449 44 10196 90816 9 9 40 59701 50726 2 7 491176 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_6 : entry 407 449 44 10196 90816 9 9 40 50726 41879 2 7 452949 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_7 : entry 407 449 44 10196 90816 9 9 40 41879 33554 2 7 411788 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_8 : entry 407 449 44 10196 90816 9 9 40 33554 25666 2 7 368856 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_9 : entry 407 449 44 10196 90816 9 9 40 25666 13382 3 8 322913 0 1000000 = true := by
  decide +kernel

private theorem partMini407k9v40_10 : entry 407 449 44 10196 90816 9 9 40 13382 0 3 8 233862 0 1000000 = true := by
  decide +kernel

theorem coverMini407k9v40 : Covers 407 449 44 10196 90816 9 9 40 :=
  ChainAt.cons partMini407k9v40_0 (ChainAt.cons partMini407k9v40_1 (ChainAt.cons partMini407k9v40_2 (ChainAt.cons partMini407k9v40_3 (ChainAt.cons partMini407k9v40_4 (ChainAt.cons partMini407k9v40_5 (ChainAt.cons partMini407k9v40_6 (ChainAt.cons partMini407k9v40_7 (ChainAt.cons partMini407k9v40_8 (ChainAt.cons partMini407k9v40_9 (ChainAt.endAt partMini407k9v40_10))))))))))


private theorem gainMini407k9v40 : WorstPoint.Gram.checkGain false 9 13850 407 43 = true := by
  decide +kernel

private theorem tollMini407k9v40 : PairRay.CrestPrime.toll 407 449 9 449 ≤ 10196*407 := by
  decide +kernel

theorem rangeMini407k9v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 9 ≤ Y.card) (hY : Y.card ≤ 9) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=9) (H:=9) (p:=10196) (L:=90816) (m:=44) (v:=40) (P:=13850)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k9v40 (by decide) gainMini407k9v40
    (by decide) (by decide) coverMini407k9v40

end Conjectures.Erdos272.ShortBound.Glen
