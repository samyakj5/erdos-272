module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 7 and 7 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k7v21_0 : entry 400 449 36 8332 87561 7 7 21 254000 151898 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_1 : entry 400 449 36 8332 87561 7 7 21 151898 95337 1 2 781982 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_2 : entry 400 449 36 8332 87561 7 7 21 95337 72593 1 3 620034 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_3 : entry 400 449 36 8332 87561 7 7 21 72593 63376 1 3 541362 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_4 : entry 400 449 36 8332 87561 7 7 21 63376 59796 1 4 505992 0 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_6 : entry 400 449 36 8332 87561 7 7 21 59796 53032 1 4 491565 0 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_7 : entry 400 449 36 8332 87561 7 7 21 53032 50789 1 4 463074 0 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_9 : entry 400 449 36 8332 87561 7 7 21 50789 45318 2 4 453229 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_10 : entry 400 449 36 8332 87561 7 7 21 45318 38294 2 4 428261 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_11 : entry 400 449 36 8332 87561 7 7 21 38294 30094 2 4 393878 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_12 : entry 400 449 36 8332 87561 7 7 21 30094 21592 2 4 349453 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_13 : entry 400 449 36 8332 87561 7 7 21 21592 13903 2 5 296385 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_14 : entry 400 449 36 8332 87561 7 7 21 13903 5665 2 4 238322 0 31938 = true := by
  decide +kernel

private theorem partMini400k7v21_15 : entry 400 449 36 8332 87561 7 7 21 5665 0 2 5 153033 0 31938 = true := by
  decide +kernel

private theorem chainMini400k7v21_13 : ChainAt 400 449 36 8332 87561 7 7 21 21592 0 31938 :=
  ChainAt.cons partMini400k7v21_13 (ChainAt.cons partMini400k7v21_14 (ChainAt.endAt partMini400k7v21_15))

private theorem partMini400k7v21_16 : entry 400 449 36 8332 87561 7 7 21 50789 48732 1 4 409005 31938 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_18 : entry 400 449 36 8332 87561 7 7 21 48732 42750 2 4 397856 31938 47907 = true := by
  decide +kernel

private theorem partMini400k7v21_19 : entry 400 449 36 8332 87561 7 7 21 42750 35788 2 4 363291 31938 47907 = true := by
  decide +kernel

private theorem partMini400k7v21_20 : entry 400 449 36 8332 87561 7 7 21 35788 28131 2 5 317804 31938 47907 = true := by
  decide +kernel

private theorem partMini400k7v21_21 : entry 400 449 36 8332 87561 7 7 21 28131 20011 2 5 257302 31938 47907 = true := by
  decide +kernel

private theorem partMini400k7v21_22 : entry 400 449 36 8332 87561 7 7 21 20011 9543 2 5 165542 31938 47907 = true := by
  decide +kernel

private theorem chainMini400k7v21_23 : ChainAt 400 449 36 8332 87561 7 7 21 9543 31938 47907 :=
  ChainAt.close (by decide +kernel : min 47907 (Maple.exteriorCost 9543) < 31938)

private theorem chainMini400k7v21_20 : ChainAt 400 449 36 8332 87561 7 7 21 35788 31938 47907 :=
  ChainAt.cons partMini400k7v21_20 (ChainAt.cons partMini400k7v21_21 (ChainAt.cons partMini400k7v21_22 (chainMini400k7v21_23)))

private theorem partMini400k7v21_24 : entry 400 449 36 8332 87561 7 7 21 48732 42529 2 4 368855 47907 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_25 : entry 400 449 36 8332 87561 7 7 21 42529 35502 2 4 327169 47907 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_26 : entry 400 449 36 8332 87561 7 7 21 35502 27643 2 5 270610 47907 63876 = true := by
  decide +kernel

private theorem partMini400k7v21_27 : entry 400 449 36 8332 87561 7 7 21 27643 16554 2 5 180995 47907 63876 = true := by
  decide +kernel

private theorem chainMini400k7v21_28 : ChainAt 400 449 36 8332 87561 7 7 21 16554 47907 63876 :=
  ChainAt.close (by decide +kernel : min 63876 (Maple.exteriorCost 16554) < 47907)

private theorem chainMini400k7v21_26 : ChainAt 400 449 36 8332 87561 7 7 21 35502 47907 63876 :=
  ChainAt.cons partMini400k7v21_26 (ChainAt.cons partMini400k7v21_27 (chainMini400k7v21_28))

private theorem chainMini400k7v21_17 : ChainAt 400 449 36 8332 87561 7 7 21 48732 31938 63876 :=
  ChainAt.split (mid:=47907) (ChainAt.cons partMini400k7v21_18 (ChainAt.cons partMini400k7v21_19 (chainMini400k7v21_20))) (ChainAt.cons partMini400k7v21_24 (ChainAt.cons partMini400k7v21_25 (chainMini400k7v21_26)))

private theorem chainMini400k7v21_8 : ChainAt 400 449 36 8332 87561 7 7 21 50789 0 63876 :=
  ChainAt.split (mid:=31938) (ChainAt.cons partMini400k7v21_9 (ChainAt.cons partMini400k7v21_10 (ChainAt.cons partMini400k7v21_11 (ChainAt.cons partMini400k7v21_12 (chainMini400k7v21_13))))) (ChainAt.cons partMini400k7v21_16 (chainMini400k7v21_17))

private theorem partMini400k7v21_29 : entry 400 449 36 8332 87561 7 7 21 59796 53362 1 4 406247 63876 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_30 : entry 400 449 36 8332 87561 7 7 21 53362 49249 1 4 366003 63876 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_31 : entry 400 449 36 8332 87561 7 7 21 49249 47093 1 4 337161 63876 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_33 : entry 400 449 36 8332 87561 7 7 21 47093 42604 2 4 320739 63876 81486 = true := by
  decide +kernel

private theorem partMini400k7v21_34 : entry 400 449 36 8332 87561 7 7 21 42604 37408 2 4 282580 63876 81486 = true := by
  decide +kernel

private theorem partMini400k7v21_35 : entry 400 449 36 8332 87561 7 7 21 37408 30150 2 5 227498 63876 81486 = true := by
  decide +kernel

private theorem chainMini400k7v21_36 : ChainAt 400 449 36 8332 87561 7 7 21 30150 63876 81486 :=
  ChainAt.close (by decide +kernel : min 81486 (Maple.exteriorCost 30150) < 63876)

private theorem partMini400k7v21_37 : entry 400 449 36 8332 87561 7 7 21 47093 42531 2 4 262984 81486 1000000 = true := by
  decide +kernel

private theorem partMini400k7v21_38 : entry 400 449 36 8332 87561 7 7 21 42531 33667 2 5 201426 81486 1000000 = true := by
  decide +kernel

private theorem chainMini400k7v21_39 : ChainAt 400 449 36 8332 87561 7 7 21 33667 81486 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33667) < 81486)

private theorem chainMini400k7v21_32 : ChainAt 400 449 36 8332 87561 7 7 21 47093 63876 1000000 :=
  ChainAt.split (mid:=81486) (ChainAt.cons partMini400k7v21_33 (ChainAt.cons partMini400k7v21_34 (ChainAt.cons partMini400k7v21_35 (chainMini400k7v21_36)))) (ChainAt.cons partMini400k7v21_37 (ChainAt.cons partMini400k7v21_38 (chainMini400k7v21_39)))

private theorem chainMini400k7v21_5 : ChainAt 400 449 36 8332 87561 7 7 21 59796 0 1000000 :=
  ChainAt.split (mid:=63876) (ChainAt.cons partMini400k7v21_6 (ChainAt.cons partMini400k7v21_7 (chainMini400k7v21_8))) (ChainAt.cons partMini400k7v21_29 (ChainAt.cons partMini400k7v21_30 (ChainAt.cons partMini400k7v21_31 (chainMini400k7v21_32))))

theorem coverMini400k7v21 : Covers 400 449 36 8332 87561 7 7 21 :=
  ChainAt.cons partMini400k7v21_0 (ChainAt.cons partMini400k7v21_1 (ChainAt.cons partMini400k7v21_2 (ChainAt.cons partMini400k7v21_3 (ChainAt.cons partMini400k7v21_4 (chainMini400k7v21_5)))))


private theorem gainMini400k7v21 : WorstPoint.Gram.checkGain false 7 8004 400 50 = true := by
  decide +kernel

private theorem tollMini400k7v21 : PairRay.CrestPrime.toll 400 449 7 449 ≤ 8332*400 := by
  decide +kernel

theorem rangeMini400k7v21 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 7 ≤ Y.card) (hY : Y.card ≤ 7) (hb : 21 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=7) (H:=7) (p:=8332) (L:=87561) (m:=36) (v:=21) (P:=8004)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k7v21 (by decide) gainMini400k7v21
    (by decide) (by decide) coverMini400k7v21

end Conjectures.Erdos272.ShortBound.Glen
