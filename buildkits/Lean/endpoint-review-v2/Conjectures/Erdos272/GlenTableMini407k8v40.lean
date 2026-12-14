module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 8 and 8 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k8v40_0 : entry 407 449 44 8977 89231 8 8 40 254000 125962 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_1 : entry 407 449 44 8977 89231 8 8 40 125962 84107 1 4 712323 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_2 : entry 407 449 44 8977 89231 8 8 40 84107 65933 1 6 582525 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_3 : entry 407 449 44 8977 89231 8 8 40 65933 61064 1 6 516049 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_4 : entry 407 449 44 8977 89231 8 8 40 61064 57524 2 6 496723 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_5 : entry 407 449 44 8977 89231 8 8 40 57524 53210 2 6 482184 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_6 : entry 407 449 44 8977 89231 8 8 40 53210 47938 2 7 463846 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_7 : entry 407 449 44 8977 89231 8 8 40 47938 41924 2 7 440395 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_8 : entry 407 449 44 8977 89231 8 8 40 41924 35058 2 7 412008 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_9 : entry 407 449 44 8977 89231 8 8 40 35058 27281 2 7 376976 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_10 : entry 407 449 44 8977 89231 8 8 40 27281 18503 2 7 332840 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_11 : entry 407 449 44 8977 89231 8 8 40 18503 8859 2 7 274552 0 1000000 = true := by
  decide +kernel

private theorem partMini407k8v40_12 : entry 407 449 44 8977 89231 8 8 40 8859 0 2 8 190745 0 1000000 = true := by
  decide +kernel

theorem coverMini407k8v40 : Covers 407 449 44 8977 89231 8 8 40 :=
  ChainAt.cons partMini407k8v40_0 (ChainAt.cons partMini407k8v40_1 (ChainAt.cons partMini407k8v40_2 (ChainAt.cons partMini407k8v40_3 (ChainAt.cons partMini407k8v40_4 (ChainAt.cons partMini407k8v40_5 (ChainAt.cons partMini407k8v40_6 (ChainAt.cons partMini407k8v40_7 (ChainAt.cons partMini407k8v40_8 (ChainAt.cons partMini407k8v40_9 (ChainAt.cons partMini407k8v40_10 (ChainAt.cons partMini407k8v40_11 (ChainAt.endAt partMini407k8v40_12))))))))))))


private theorem gainMini407k8v40 : WorstPoint.Gram.checkGain false 8 11004 407 43 = true := by
  decide +kernel

private theorem tollMini407k8v40 : PairRay.CrestPrime.toll 407 449 8 449 ≤ 8977*407 := by
  decide +kernel

theorem rangeMini407k8v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=8) (H:=8) (p:=8977) (L:=89231) (m:=44) (v:=40) (P:=11004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k8v40 (by decide) gainMini407k8v40
    (by decide) (by decide) coverMini407k8v40

end Conjectures.Erdos272.ShortBound.Glen
