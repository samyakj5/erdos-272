module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 6 and 6 and an avoider of size at least 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini400k6v37_0 : entry 400 449 39 6561 85769 6 6 37 254000 98022 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_1 : entry 400 449 39 6561 85769 6 6 37 98022 52751 1 4 628670 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_2 : entry 400 449 39 6561 85769 6 6 37 52751 40672 1 4 461852 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_3 : entry 400 449 39 6561 85769 6 6 37 40672 37650 1 5 405847 0 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_5 : entry 400 449 39 6561 85769 6 6 37 37650 33762 1 5 390573 0 39186 = true := by
  decide +kernel

private theorem partMini400k6v37_7 : entry 400 449 39 6561 85769 6 6 37 33762 31632 1 5 369989 0 19593 = true := by
  decide +kernel

private theorem partMini400k6v37_9 : entry 400 449 39 6561 85769 6 6 37 31632 26344 2 5 358208 0 9796 = true := by
  decide +kernel

private theorem partMini400k6v37_10 : entry 400 449 39 6561 85769 6 6 37 26344 17851 2 6 327117 0 9796 = true := by
  decide +kernel

private theorem partMini400k6v37_11 : entry 400 449 39 6561 85769 6 6 37 17851 3681 2 7 269716 0 9796 = true := by
  decide +kernel

private theorem partMini400k6v37_12 : entry 400 449 39 6561 85769 6 6 37 3681 0 2 7 123843 0 9796 = true := by
  decide +kernel

private theorem partMini400k6v37_13 : entry 400 449 39 6561 85769 6 6 37 31632 26887 2 5 339454 9796 19593 = true := by
  decide +kernel

private theorem partMini400k6v37_14 : entry 400 449 39 6561 85769 6 6 37 26887 19274 2 6 309032 9796 19593 = true := by
  decide +kernel

private theorem partMini400k6v37_15 : entry 400 449 39 6561 85769 6 6 37 19274 7466 2 6 252296 9796 19593 = true := by
  decide +kernel

private theorem partMini400k6v37_16 : entry 400 449 39 6561 85769 6 6 37 7466 0 2 7 114120 9796 19593 = true := by
  decide +kernel

private theorem chainMini400k6v37_8 : ChainAt 400 449 39 6561 85769 6 6 37 31632 0 19593 :=
  ChainAt.split (mid:=9796) (ChainAt.cons partMini400k6v37_9 (ChainAt.cons partMini400k6v37_10 (ChainAt.cons partMini400k6v37_11 (ChainAt.endAt partMini400k6v37_12)))) (ChainAt.cons partMini400k6v37_13 (ChainAt.cons partMini400k6v37_14 (ChainAt.cons partMini400k6v37_15 (ChainAt.endAt partMini400k6v37_16))))

private theorem partMini400k6v37_18 : entry 400 449 39 6561 85769 6 6 37 33762 30918 2 5 332329 19593 29389 = true := by
  decide +kernel

private theorem partMini400k6v37_19 : entry 400 449 39 6561 85769 6 6 37 30918 26345 2 5 313418 19593 29389 = true := by
  decide +kernel

private theorem partMini400k6v37_20 : entry 400 449 39 6561 85769 6 6 37 26345 19150 2 5 280120 19593 29389 = true := by
  decide +kernel

private theorem partMini400k6v37_21 : entry 400 449 39 6561 85769 6 6 37 19150 8327 2 6 216510 19593 29389 = true := by
  decide +kernel

private theorem chainMini400k6v37_22 : ChainAt 400 449 39 6561 85769 6 6 37 8327 19593 29389 :=
  ChainAt.close (by decide +kernel : min 29389 (Maple.exteriorCost 8327) < 19593)

private theorem partMini400k6v37_23 : entry 400 449 39 6561 85769 6 6 37 33762 30676 2 5 309619 29389 39186 = true := by
  decide +kernel

private theorem partMini400k6v37_24 : entry 400 449 39 6561 85769 6 6 37 30676 25800 2 5 286428 29389 39186 = true := by
  decide +kernel

private theorem partMini400k6v37_25 : entry 400 449 39 6561 85769 6 6 37 25800 18290 2 5 244694 29389 39186 = true := by
  decide +kernel

private theorem partMini400k6v37_26 : entry 400 449 39 6561 85769 6 6 37 18290 6743 2 6 155363 29389 39186 = true := by
  decide +kernel

private theorem chainMini400k6v37_27 : ChainAt 400 449 39 6561 85769 6 6 37 6743 29389 39186 :=
  ChainAt.close (by decide +kernel : min 39186 (Maple.exteriorCost 6743) < 29389)

private theorem chainMini400k6v37_17 : ChainAt 400 449 39 6561 85769 6 6 37 33762 19593 39186 :=
  ChainAt.split (mid:=29389) (ChainAt.cons partMini400k6v37_18 (ChainAt.cons partMini400k6v37_19 (ChainAt.cons partMini400k6v37_20 (ChainAt.cons partMini400k6v37_21 (chainMini400k6v37_22))))) (ChainAt.cons partMini400k6v37_23 (ChainAt.cons partMini400k6v37_24 (ChainAt.cons partMini400k6v37_25 (ChainAt.cons partMini400k6v37_26 (chainMini400k6v37_27)))))

private theorem chainMini400k6v37_6 : ChainAt 400 449 39 6561 85769 6 6 37 33762 0 39186 :=
  ChainAt.split (mid:=19593) (ChainAt.cons partMini400k6v37_7 (chainMini400k6v37_8)) (chainMini400k6v37_17)

private theorem partMini400k6v37_28 : entry 400 449 39 6561 85769 6 6 37 37650 34758 1 5 313281 39186 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_31 : entry 400 449 39 6561 85769 6 6 37 34758 31926 2 5 291077 39186 47418 = true := by
  decide +kernel

private theorem partMini400k6v37_32 : entry 400 449 39 6561 85769 6 6 37 31926 27069 2 5 267225 39186 47418 = true := by
  decide +kernel

private theorem partMini400k6v37_33 : entry 400 449 39 6561 85769 6 6 37 27069 19416 2 5 218998 39186 47418 = true := by
  decide +kernel

private theorem partMini400k6v37_34 : entry 400 449 39 6561 85769 6 6 37 19416 4888 2 7 70454 39186 47418 = true := by
  decide +kernel

private theorem chainMini400k6v37_35 : ChainAt 400 449 39 6561 85769 6 6 37 4888 39186 47418 :=
  ChainAt.close (by decide +kernel : min 47418 (Maple.exteriorCost 4888) < 39186)

private theorem partMini400k6v37_36 : entry 400 449 39 6561 85769 6 6 37 34758 31387 2 5 265428 47418 55651 = true := by
  decide +kernel

private theorem partMini400k6v37_37 : entry 400 449 39 6561 85769 6 6 37 31387 25795 2 6 231469 47418 55651 = true := by
  decide +kernel

private theorem partMini400k6v37_38 : entry 400 449 39 6561 85769 6 6 37 25795 15901 2 6 152838 47418 55651 = true := by
  decide +kernel

private theorem chainMini400k6v37_39 : ChainAt 400 449 39 6561 85769 6 6 37 15901 47418 55651 :=
  ChainAt.close (by decide +kernel : min 55651 (Maple.exteriorCost 15901) < 47418)

private theorem chainMini400k6v37_30 : ChainAt 400 449 39 6561 85769 6 6 37 34758 39186 55651 :=
  ChainAt.split (mid:=47418) (ChainAt.cons partMini400k6v37_31 (ChainAt.cons partMini400k6v37_32 (ChainAt.cons partMini400k6v37_33 (ChainAt.cons partMini400k6v37_34 (chainMini400k6v37_35))))) (ChainAt.cons partMini400k6v37_36 (ChainAt.cons partMini400k6v37_37 (ChainAt.cons partMini400k6v37_38 (chainMini400k6v37_39))))

private theorem partMini400k6v37_40 : entry 400 449 39 6561 85769 6 6 37 34758 32549 1 6 233728 55651 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_41 : entry 400 449 39 6561 85769 6 6 37 32549 27903 2 6 206445 55651 1000000 = true := by
  decide +kernel

private theorem partMini400k6v37_42 : entry 400 449 39 6561 85769 6 6 37 27903 16968 2 6 116521 55651 1000000 = true := by
  decide +kernel

private theorem chainMini400k6v37_43 : ChainAt 400 449 39 6561 85769 6 6 37 16968 55651 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16968) < 55651)

private theorem chainMini400k6v37_29 : ChainAt 400 449 39 6561 85769 6 6 37 34758 39186 1000000 :=
  ChainAt.split (mid:=55651) (chainMini400k6v37_30) (ChainAt.cons partMini400k6v37_40 (ChainAt.cons partMini400k6v37_41 (ChainAt.cons partMini400k6v37_42 (chainMini400k6v37_43))))

private theorem chainMini400k6v37_4 : ChainAt 400 449 39 6561 85769 6 6 37 37650 0 1000000 :=
  ChainAt.split (mid:=39186) (ChainAt.cons partMini400k6v37_5 (chainMini400k6v37_6)) (ChainAt.cons partMini400k6v37_28 (chainMini400k6v37_29))

theorem coverMini400k6v37 : Covers 400 449 39 6561 85769 6 6 37 :=
  ChainAt.cons partMini400k6v37_0 (ChainAt.cons partMini400k6v37_1 (ChainAt.cons partMini400k6v37_2 (ChainAt.cons partMini400k6v37_3 (chainMini400k6v37_4))))


private theorem gainMini400k6v37 : WorstPoint.Gram.checkGain false 6 4831 400 50 = true := by
  decide +kernel

private theorem tollMini400k6v37 : PairRay.CrestPrime.toll 400 449 6 449 ≤ 6561*400 := by
  decide +kernel

theorem rangeMini400k6v37 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 400 ≤ n) (hM : n ≤ 449)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 37 ≤ B.card) (hB : B.card ≤ 39) :
    F.card ≤ szabo n :=
  finish (N:=400) (M:=449) (k:=6) (H:=6) (p:=6561) (L:=85769) (m:=39) (v:=37) (P:=4831)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini400k6v37 (by decide) gainMini400k6v37
    (by decide) (by decide) coverMini400k6v37

end Conjectures.Erdos272.ShortBound.Glen
