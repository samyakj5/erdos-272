module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 13 and 13 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k13v40_0 : entry 407 449 44 13166 96366 13 13 40 254000 186565 1 6 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_1 : entry 407 449 44 13166 96366 13 13 40 186565 150935 1 6 866364 0 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_2 : entry 407 449 44 13166 96366 13 13 40 150935 133993 1 6 779508 0 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_3 : entry 407 449 44 13166 96366 13 13 40 133993 128141 1 7 734602 0 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_4 : entry 407 449 44 13166 96366 13 13 40 128141 126142 1 7 718436 0 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_6 : entry 407 449 44 13166 96366 13 13 40 126142 106902 2 7 712830 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_7 : entry 407 449 44 13166 96366 13 13 40 106902 86607 2 8 656418 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_8 : entry 407 449 44 13166 96366 13 13 40 86607 73866 3 8 591082 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_9 : entry 407 449 44 13166 96366 13 13 40 73866 65742 3 8 546067 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_10 : entry 407 449 44 13166 96366 13 13 40 65742 60326 3 8 515305 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_11 : entry 407 449 44 13166 96366 13 13 40 60326 55396 3 8 493728 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_12 : entry 407 449 44 13166 96366 13 13 40 55396 50884 3 8 473228 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_13 : entry 407 449 44 13166 96366 13 13 40 50884 46960 3 8 453650 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_14 : entry 407 449 44 13166 96366 13 13 40 46960 43659 3 8 435906 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_15 : entry 407 449 44 13166 96366 13 13 40 43659 40206 4 8 420395 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_16 : entry 407 449 44 13166 96366 13 13 40 40206 36456 4 8 403529 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_17 : entry 407 449 44 13166 96366 13 13 40 36456 32346 4 8 384370 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_18 : entry 407 449 44 13166 96366 13 13 40 32346 28003 4 8 362200 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_19 : entry 407 449 44 13166 96366 13 13 40 28003 23643 4 8 337182 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_20 : entry 407 449 44 13166 96366 13 13 40 23643 18428 4 8 310026 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_21 : entry 407 449 44 13166 96366 13 13 40 18428 13070 4 8 274000 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_22 : entry 407 449 44 13166 96366 13 13 40 13070 1341 3 9 231149 0 148066 = true := by
  decide +kernel

private theorem partMini407k13v40_23 : entry 407 449 44 13166 96366 13 13 40 1341 0 2 9 75740 0 148066 = true := by
  decide +kernel

private theorem chainMini407k13v40_13 : ChainAt 407 449 44 13166 96366 13 13 40 50884 0 148066 :=
  ChainAt.cons partMini407k13v40_13 (ChainAt.cons partMini407k13v40_14 (ChainAt.cons partMini407k13v40_15 (ChainAt.cons partMini407k13v40_16 (ChainAt.cons partMini407k13v40_17 (ChainAt.cons partMini407k13v40_18 (ChainAt.cons partMini407k13v40_19 (ChainAt.cons partMini407k13v40_20 (ChainAt.cons partMini407k13v40_21 (ChainAt.cons partMini407k13v40_22 (ChainAt.endAt partMini407k13v40_23))))))))))

private theorem partMini407k13v40_24 : entry 407 449 44 13166 96366 13 13 40 126142 106228 2 7 630524 148066 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_25 : entry 407 449 44 13166 96366 13 13 40 106228 88704 2 8 538772 148066 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_26 : entry 407 449 44 13166 96366 13 13 40 88704 70089 3 8 434481 148066 1000000 = true := by
  decide +kernel

private theorem partMini407k13v40_27 : entry 407 449 44 13166 96366 13 13 40 70089 47511 3 8 228973 148066 1000000 = true := by
  decide +kernel

private theorem chainMini407k13v40_28 : ChainAt 407 449 44 13166 96366 13 13 40 47511 148066 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47511) < 148066)

private theorem chainMini407k13v40_5 : ChainAt 407 449 44 13166 96366 13 13 40 126142 0 1000000 :=
  ChainAt.split (mid:=148066) (ChainAt.cons partMini407k13v40_6 (ChainAt.cons partMini407k13v40_7 (ChainAt.cons partMini407k13v40_8 (ChainAt.cons partMini407k13v40_9 (ChainAt.cons partMini407k13v40_10 (ChainAt.cons partMini407k13v40_11 (ChainAt.cons partMini407k13v40_12 (chainMini407k13v40_13)))))))) (ChainAt.cons partMini407k13v40_24 (ChainAt.cons partMini407k13v40_25 (ChainAt.cons partMini407k13v40_26 (ChainAt.cons partMini407k13v40_27 (chainMini407k13v40_28)))))

theorem coverMini407k13v40 : Covers 407 449 44 13166 96366 13 13 40 :=
  ChainAt.cons partMini407k13v40_0 (ChainAt.cons partMini407k13v40_1 (ChainAt.cons partMini407k13v40_2 (ChainAt.cons partMini407k13v40_3 (ChainAt.cons partMini407k13v40_4 (chainMini407k13v40_5)))))


private theorem gainMini407k13v40 : WorstPoint.Gram.checkGain false 13 23819 407 43 = true := by
  decide +kernel

private theorem tollMini407k13v40 : PairRay.CrestPrime.toll 407 449 13 449 ≤ 13166*407 := by
  decide +kernel

theorem rangeMini407k13v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 13 ≤ Y.card) (hY : Y.card ≤ 13) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=13) (H:=13) (p:=13166) (L:=96366) (m:=44) (v:=40) (P:=23819)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k13v40 (by decide) gainMini407k13v40
    (by decide) (by decide) coverMini407k13v40

end Conjectures.Erdos272.ShortBound.Glen
