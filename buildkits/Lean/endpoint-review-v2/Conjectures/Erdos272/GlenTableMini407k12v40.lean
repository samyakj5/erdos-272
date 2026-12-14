module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 12 and 12 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k12v40_0 : entry 407 449 44 12129 95096 12 12 40 254000 175635 1 5 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_1 : entry 407 449 44 12129 95096 12 12 40 175635 133937 1 5 840677 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_2 : entry 407 449 44 12129 95096 12 12 40 133937 119009 1 6 734449 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_3 : entry 407 449 44 12129 95096 12 12 40 119009 107767 1 7 692454 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_4 : entry 407 449 44 12129 95096 12 12 40 107767 98468 2 7 659058 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_5 : entry 407 449 44 12129 95096 12 12 40 98468 88480 2 7 630093 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_6 : entry 407 449 44 12129 95096 12 12 40 88480 79669 2 7 597412 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_7 : entry 407 449 44 12129 95096 12 12 40 79669 71346 2 7 567014 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_8 : entry 407 449 44 12129 95096 12 12 40 71346 63729 3 8 536714 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_9 : entry 407 449 44 12129 95096 12 12 40 63729 55791 3 8 507393 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_10 : entry 407 449 44 12129 95096 12 12 40 55791 47900 3 8 474903 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_11 : entry 407 449 44 12129 95096 12 12 40 47900 40469 3 8 440222 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_12 : entry 407 449 44 12129 95096 12 12 40 40469 33508 3 8 404839 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_13 : entry 407 449 44 12129 95096 12 12 40 33508 26506 4 8 368604 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_14 : entry 407 449 44 12129 95096 12 12 40 26506 18081 4 8 328114 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_15 : entry 407 449 44 12129 95096 12 12 40 18081 7300 4 8 271432 0 1000000 = true := by
  decide +kernel

private theorem partMini407k12v40_16 : entry 407 449 44 12129 95096 12 12 40 7300 0 3 9 173381 0 1000000 = true := by
  decide +kernel

private theorem chainMini407k12v40_13 : ChainAt 407 449 44 12129 95096 12 12 40 33508 0 1000000 :=
  ChainAt.cons partMini407k12v40_13 (ChainAt.cons partMini407k12v40_14 (ChainAt.cons partMini407k12v40_15 (ChainAt.endAt partMini407k12v40_16)))

theorem coverMini407k12v40 : Covers 407 449 44 12129 95096 12 12 40 :=
  ChainAt.cons partMini407k12v40_0 (ChainAt.cons partMini407k12v40_1 (ChainAt.cons partMini407k12v40_2 (ChainAt.cons partMini407k12v40_3 (ChainAt.cons partMini407k12v40_4 (ChainAt.cons partMini407k12v40_5 (ChainAt.cons partMini407k12v40_6 (ChainAt.cons partMini407k12v40_7 (ChainAt.cons partMini407k12v40_8 (ChainAt.cons partMini407k12v40_9 (ChainAt.cons partMini407k12v40_10 (ChainAt.cons partMini407k12v40_11 (ChainAt.cons partMini407k12v40_12 (chainMini407k12v40_13)))))))))))))


private theorem gainMini407k12v40 : WorstPoint.Gram.checkGain false 12 21537 407 43 = true := by
  decide +kernel

private theorem tollMini407k12v40 : PairRay.CrestPrime.toll 407 449 12 449 ≤ 12129*407 := by
  decide +kernel

theorem rangeMini407k12v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 12 ≤ Y.card) (hY : Y.card ≤ 12) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=12) (H:=12) (p:=12129) (L:=95096) (m:=44) (v:=40) (P:=21537)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k12v40 (by decide) gainMini407k12v40
    (by decide) (by decide) coverMini407k12v40

end Conjectures.Erdos272.ShortBound.Glen
