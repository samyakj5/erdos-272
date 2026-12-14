module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 7 and 7 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k7v40_0 : entry 407 449 44 8117 87561 7 7 40 254000 111547 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_1 : entry 407 449 44 8117 87561 7 7 40 111547 68822 1 4 670474 0 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_2 : entry 407 449 44 8117 87561 7 7 40 68822 56628 1 5 527179 0 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_3 : entry 407 449 44 8117 87561 7 7 40 56628 53776 1 5 478433 0 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_5 : entry 407 449 44 8117 87561 7 7 40 53776 47948 2 6 466294 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_6 : entry 407 449 44 8117 87561 7 7 40 47948 41701 2 6 440441 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_7 : entry 407 449 44 8117 87561 7 7 40 41701 34853 2 6 410917 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_8 : entry 407 449 44 8117 87561 7 7 40 34853 27693 2 7 375880 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_9 : entry 407 449 44 8117 87561 7 7 40 27693 21713 2 7 335325 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_10 : entry 407 449 44 8117 87561 7 7 40 21713 13420 2 7 297207 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_11 : entry 407 449 44 8117 87561 7 7 40 13420 2679 2 7 234190 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_12 : entry 407 449 44 8117 87561 7 7 40 2679 0 2 7 106019 0 57028 = true := by
  decide +kernel

private theorem partMini407k7v40_13 : entry 407 449 44 8117 87561 7 7 40 53776 50508 1 6 382484 57028 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_14 : entry 407 449 44 8117 87561 7 7 40 50508 47582 2 6 361569 57028 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_15 : entry 407 449 44 8117 87561 7 7 40 47582 42990 2 6 341529 57028 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_16 : entry 407 449 44 8117 87561 7 7 40 42990 36001 2 7 306826 57028 1000000 = true := by
  decide +kernel

private theorem partMini407k7v40_17 : entry 407 449 44 8117 87561 7 7 40 36001 25767 2 7 241738 57028 1000000 = true := by
  decide +kernel

private theorem chainMini407k7v40_18 : ChainAt 407 449 44 8117 87561 7 7 40 25767 57028 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 25767) < 57028)

private theorem chainMini407k7v40_4 : ChainAt 407 449 44 8117 87561 7 7 40 53776 0 1000000 :=
  ChainAt.split (mid:=57028) (ChainAt.cons partMini407k7v40_5 (ChainAt.cons partMini407k7v40_6 (ChainAt.cons partMini407k7v40_7 (ChainAt.cons partMini407k7v40_8 (ChainAt.cons partMini407k7v40_9 (ChainAt.cons partMini407k7v40_10 (ChainAt.cons partMini407k7v40_11 (ChainAt.endAt partMini407k7v40_12)))))))) (ChainAt.cons partMini407k7v40_13 (ChainAt.cons partMini407k7v40_14 (ChainAt.cons partMini407k7v40_15 (ChainAt.cons partMini407k7v40_16 (ChainAt.cons partMini407k7v40_17 (chainMini407k7v40_18))))))

theorem coverMini407k7v40 : Covers 407 449 44 8117 87561 7 7 40 :=
  ChainAt.cons partMini407k7v40_0 (ChainAt.cons partMini407k7v40_1 (ChainAt.cons partMini407k7v40_2 (ChainAt.cons partMini407k7v40_3 (chainMini407k7v40_4))))


private theorem gainMini407k7v40 : WorstPoint.Gram.checkGain false 7 8004 407 43 = true := by
  decide +kernel

private theorem tollMini407k7v40 : PairRay.CrestPrime.toll 407 449 7 449 ≤ 8117*407 := by
  decide +kernel

theorem rangeMini407k7v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 7 ≤ Y.card) (hY : Y.card ≤ 7) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=7) (H:=7) (p:=8117) (L:=87561) (m:=44) (v:=40) (P:=8004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k7v40 (by decide) gainMini407k7v40
    (by decide) (by decide) coverMini407k7v40

end Conjectures.Erdos272.ShortBound.Glen
