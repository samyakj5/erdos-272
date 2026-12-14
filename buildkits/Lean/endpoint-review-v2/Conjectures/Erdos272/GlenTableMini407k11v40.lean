module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 11 and 11 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k11v40_0 : entry 407 449 44 11621 93745 11 11 40 254000 165594 1 5 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_1 : entry 407 449 44 11621 93745 11 11 40 165594 119581 1 5 816365 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_2 : entry 407 449 44 11621 93745 11 11 40 119581 100408 1 6 694110 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_3 : entry 407 449 44 11621 93745 11 11 40 100408 89216 2 7 636245 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_4 : entry 407 449 44 11621 93745 11 11 40 89216 78531 2 7 599881 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_5 : entry 407 449 44 11621 93745 11 11 40 78531 67171 2 7 562968 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_6 : entry 407 449 44 11621 93745 11 11 40 67171 57796 2 7 520848 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_7 : entry 407 449 44 11621 93745 11 11 40 57796 49589 3 8 483316 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_8 : entry 407 449 44 11621 93745 11 11 40 49589 40373 3 8 447872 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_9 : entry 407 449 44 11621 93745 11 11 40 40373 30678 3 8 404361 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_10 : entry 407 449 44 11621 93745 11 11 40 30678 20641 3 8 352803 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_11 : entry 407 449 44 11621 93745 11 11 40 20641 9377 3 8 289840 0 1000000 = true := by
  decide +kernel

private theorem partMini407k11v40_12 : entry 407 449 44 11621 93745 11 11 40 9377 0 3 8 196170 0 1000000 = true := by
  decide +kernel

theorem coverMini407k11v40 : Covers 407 449 44 11621 93745 11 11 40 :=
  ChainAt.cons partMini407k11v40_0 (ChainAt.cons partMini407k11v40_1 (ChainAt.cons partMini407k11v40_2 (ChainAt.cons partMini407k11v40_3 (ChainAt.cons partMini407k11v40_4 (ChainAt.cons partMini407k11v40_5 (ChainAt.cons partMini407k11v40_6 (ChainAt.cons partMini407k11v40_7 (ChainAt.cons partMini407k11v40_8 (ChainAt.cons partMini407k11v40_9 (ChainAt.cons partMini407k11v40_10 (ChainAt.cons partMini407k11v40_11 (ChainAt.endAt partMini407k11v40_12))))))))))))


private theorem gainMini407k11v40 : WorstPoint.Gram.checkGain false 11 19111 407 43 = true := by
  decide +kernel

private theorem tollMini407k11v40 : PairRay.CrestPrime.toll 407 449 11 449 ≤ 11621*407 := by
  decide +kernel

theorem rangeMini407k11v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 11 ≤ Y.card) (hY : Y.card ≤ 11) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=11) (H:=11) (p:=11621) (L:=93745) (m:=44) (v:=40) (P:=19111)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k11v40 (by decide) gainMini407k11v40
    (by decide) (by decide) coverMini407k11v40

end Conjectures.Erdos272.ShortBound.Glen
