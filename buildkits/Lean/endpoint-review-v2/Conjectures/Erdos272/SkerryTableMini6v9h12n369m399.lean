module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 9 and 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v9h12n369m399_1 : entry 369 399 12 6735 86082 6 6 9 254000 217549 1 2 0 0 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_2 : entry 369 399 12 6735 86082 6 6 9 217549 202277 1 2 936177 0 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_3 : entry 369 399 12 6735 86082 6 6 9 202277 194957 1 2 902839 0 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_4 : entry 369 399 12 6735 86082 6 6 9 194957 190741 1 2 886413 0 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_5 : entry 369 399 12 6735 86082 6 6 9 190741 188515 1 2 876813 0 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_7 : entry 369 399 12 6735 86082 6 6 9 188515 168640 1 2 871701 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_8 : entry 369 399 12 6735 86082 6 6 9 168640 150788 1 2 824651 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_9 : entry 369 399 12 6735 86082 6 6 9 150788 137068 1 2 779963 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_10 : entry 369 399 12 6735 86082 6 6 9 137068 126119 1 2 743788 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_11 : entry 369 399 12 6735 86082 6 6 9 126119 115588 1 2 713599 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_12 : entry 369 399 12 6735 86082 6 6 9 115588 92031 1 2 683299 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_13 : entry 369 399 12 6735 86082 6 6 9 92031 65388 1 2 610067 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_14 : entry 369 399 12 6735 86082 6 6 9 65388 37505 1 2 514756 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_15 : entry 369 399 12 6735 86082 6 6 9 37505 14534 1 2 390659 0 250000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_16 : entry 369 399 12 6735 86082 6 6 9 14534 0 1 2 244449 0 250000 = true := by
  decide +kernel

private theorem chainMini6v9h12n369m399_13 : ChainAt 369 399 12 6735 86082 6 6 9 92031 0 250000 :=
  ChainAt.cons partMini6v9h12n369m399_13 (ChainAt.cons partMini6v9h12n369m399_14 (ChainAt.cons partMini6v9h12n369m399_15 (ChainAt.endAt partMini6v9h12n369m399_16)))

private theorem partMini6v9h12n369m399_17 : entry 369 399 12 6735 86082 6 6 9 188515 157293 1 2 815971 250000 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_18 : entry 369 399 12 6735 86082 6 6 9 157293 110896 1 2 691138 250000 500000 = true := by
  decide +kernel

private theorem partMini6v9h12n369m399_19 : entry 369 399 12 6735 86082 6 6 9 110896 42906 1 2 331335 250000 500000 = true := by
  decide +kernel

private theorem chainMini6v9h12n369m399_20 : ChainAt 369 399 12 6735 86082 6 6 9 42906 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 42906) < 250000)

private theorem chainMini6v9h12n369m399_6 : ChainAt 369 399 12 6735 86082 6 6 9 188515 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partMini6v9h12n369m399_7 (ChainAt.cons partMini6v9h12n369m399_8 (ChainAt.cons partMini6v9h12n369m399_9 (ChainAt.cons partMini6v9h12n369m399_10 (ChainAt.cons partMini6v9h12n369m399_11 (ChainAt.cons partMini6v9h12n369m399_12 (chainMini6v9h12n369m399_13))))))) (ChainAt.cons partMini6v9h12n369m399_17 (ChainAt.cons partMini6v9h12n369m399_18 (ChainAt.cons partMini6v9h12n369m399_19 (chainMini6v9h12n369m399_20))))

private theorem partMini6v9h12n369m399_21 : entry 369 399 12 6735 86082 6 6 9 254000 186808 1 2 0 500000 1000000 = true := by
  decide +kernel

private theorem chainMini6v9h12n369m399_22 : ChainAt 369 399 12 6735 86082 6 6 9 186808 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186808) < 500000)

private theorem chainMini6v9h12n369m399_0 : ChainAt 369 399 12 6735 86082 6 6 9 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partMini6v9h12n369m399_1 (ChainAt.cons partMini6v9h12n369m399_2 (ChainAt.cons partMini6v9h12n369m399_3 (ChainAt.cons partMini6v9h12n369m399_4 (ChainAt.cons partMini6v9h12n369m399_5 (chainMini6v9h12n369m399_6)))))) (ChainAt.cons partMini6v9h12n369m399_21 (chainMini6v9h12n369m399_22))

theorem coverMini6v9h12n369m399 : Covers 369 399 12 6735 86082 6 6 9 :=
  chainMini6v9h12n369m399_0

private theorem gainMini6v9h12n369m399 : WorstPoint.Gram.checkGain false 6 5331 369 31 = true := by
  decide +kernel

private theorem tollMini6v9h12n369m399 : PairRay.CrestPrime.toll 369 399 6 399 ≤ 6735*369 := by
  decide +kernel

theorem rangeMini6v9h12n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 9 ≤ B.card) (hB : B.card ≤ 12) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=6) (H:=6) (p:=6735) (L:=86082) (m:=12) (v:=9) (P:=5331)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v9h12n369m399 (by decide) gainMini6v9h12n369m399
    (by decide) (by decide) coverMini6v9h12n369m399

end Conjectures.Erdos272.ShortBound.Skerry
