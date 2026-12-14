module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 6 and 6 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini425k6v21_0 : entry 425 449 36 5955 86150 6 6 21 254000 126449 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_1 : entry 425 449 36 5955 86150 6 6 21 126449 64962 1 2 713694 0 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_2 : entry 425 449 36 5955 86150 6 6 21 64962 43915 1 3 512253 0 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_3 : entry 425 449 36 5955 86150 6 6 21 43915 35435 1 3 421619 0 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_4 : entry 425 449 36 5955 86150 6 6 21 35435 31400 1 4 378984 0 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_6 : entry 425 449 36 5955 86150 6 6 21 31400 27111 1 4 356901 0 32453 = true := by
  decide +kernel

private theorem partMini425k6v21_7 : entry 425 449 36 5955 86150 6 6 21 27111 24205 2 4 331809 0 32453 = true := by
  decide +kernel

private theorem partMini425k6v21_8 : entry 425 449 36 5955 86150 6 6 21 24205 19155 2 4 313660 0 32453 = true := by
  decide +kernel

private theorem partMini425k6v21_9 : entry 425 449 36 5955 86150 6 6 21 19155 10720 2 4 279304 0 32453 = true := by
  decide +kernel

private theorem partMini425k6v21_10 : entry 425 449 36 5955 86150 6 6 21 10720 0 2 4 209575 0 32453 = true := by
  decide +kernel

private theorem partMini425k6v21_11 : entry 425 449 36 5955 86150 6 6 21 31400 27816 1 4 283443 32453 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_12 : entry 425 449 36 5955 86150 6 6 21 27816 23600 2 4 252695 32453 1000000 = true := by
  decide +kernel

private theorem partMini425k6v21_13 : entry 425 449 36 5955 86150 6 6 21 23600 14069 2 4 209731 32453 1000000 = true := by
  decide +kernel

private theorem chainMini425k6v21_14 : ChainAt 425 449 36 5955 86150 6 6 21 14069 32453 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 14069) < 32453)

private theorem chainMini425k6v21_5 : ChainAt 425 449 36 5955 86150 6 6 21 31400 0 1000000 :=
  ChainAt.split (mid:=32453) (ChainAt.cons partMini425k6v21_6 (ChainAt.cons partMini425k6v21_7 (ChainAt.cons partMini425k6v21_8 (ChainAt.cons partMini425k6v21_9 (ChainAt.endAt partMini425k6v21_10))))) (ChainAt.cons partMini425k6v21_11 (ChainAt.cons partMini425k6v21_12 (ChainAt.cons partMini425k6v21_13 (chainMini425k6v21_14))))

theorem coverMini425k6v21 : Covers 425 449 36 5955 86150 6 6 21 :=
  ChainAt.cons partMini425k6v21_0 (ChainAt.cons partMini425k6v21_1 (ChainAt.cons partMini425k6v21_2 (ChainAt.cons partMini425k6v21_3 (ChainAt.cons partMini425k6v21_4 (chainMini425k6v21_5)))))


private theorem gainMini425k6v21 : WorstPoint.Gram.checkGain false 6 5470 425 25 = true := by
  decide +kernel

private theorem tollMini425k6v21 : PairRay.CrestPrime.toll 425 449 6 449 ≤ 5955*425 := by
  decide +kernel

theorem rangeMini425k6v21 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 425 ≤ n) (hM : n ≤ 449)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 21 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=425) (M:=449) (k:=6) (H:=6) (p:=5955) (L:=86150) (m:=36) (v:=21) (P:=5470)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini425k6v21 (by decide) gainMini425k6v21
    (by decide) (by decide) coverMini425k6v21

end Conjectures.Erdos272.ShortBound.Glen
