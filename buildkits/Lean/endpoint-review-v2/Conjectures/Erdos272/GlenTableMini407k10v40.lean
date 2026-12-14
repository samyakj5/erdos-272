module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 10 and 10 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k10v40_0 : entry 407 449 44 10558 92321 10 10 40 254000 155232 1 4 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_1 : entry 407 449 44 10558 92321 10 10 40 155232 107274 1 5 790490 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_2 : entry 407 449 44 10558 92321 10 10 40 107274 87016 1 6 657555 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_3 : entry 407 449 44 10558 92321 10 10 40 87016 77550 2 7 592470 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_4 : entry 407 449 44 10558 92321 10 10 40 77550 66450 2 7 559457 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_5 : entry 407 449 44 10558 92321 10 10 40 66450 56045 2 7 518058 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_6 : entry 407 449 44 10558 92321 10 10 40 56045 46820 2 7 475977 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_7 : entry 407 449 44 10558 92321 10 10 40 46820 39254 2 7 435259 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_8 : entry 407 449 44 10558 92321 10 10 40 39254 29574 3 8 398753 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_9 : entry 407 449 44 10558 92321 10 10 40 29574 17576 3 8 346442 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_10 : entry 407 449 44 10558 92321 10 10 40 17576 2759 3 8 267650 0 1000000 = true := by
  decide +kernel

private theorem partMini407k10v40_11 : entry 407 449 44 10558 92321 10 10 40 2759 0 3 8 107553 0 1000000 = true := by
  decide +kernel

theorem coverMini407k10v40 : Covers 407 449 44 10558 92321 10 10 40 :=
  ChainAt.cons partMini407k10v40_0 (ChainAt.cons partMini407k10v40_1 (ChainAt.cons partMini407k10v40_2 (ChainAt.cons partMini407k10v40_3 (ChainAt.cons partMini407k10v40_4 (ChainAt.cons partMini407k10v40_5 (ChainAt.cons partMini407k10v40_6 (ChainAt.cons partMini407k10v40_7 (ChainAt.cons partMini407k10v40_8 (ChainAt.cons partMini407k10v40_9 (ChainAt.cons partMini407k10v40_10 (ChainAt.endAt partMini407k10v40_11)))))))))))


private theorem gainMini407k10v40 : WorstPoint.Gram.checkGain false 10 16553 407 43 = true := by
  decide +kernel

private theorem tollMini407k10v40 : PairRay.CrestPrime.toll 407 449 10 449 ≤ 10558*407 := by
  decide +kernel

theorem rangeMini407k10v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 10 ≤ Y.card) (hY : Y.card ≤ 10) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=10) (H:=10) (p:=10558) (L:=92321) (m:=44) (v:=40) (P:=16553)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k10v40 (by decide) gainMini407k10v40
    (by decide) (by decide) coverMini407k10v40

end Conjectures.Erdos272.ShortBound.Glen
