module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 8 and an avoider of size between 36 and 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini8v36h43n369m399_0 : entry 369 399 43 9479 89926 8 8 36 254000 144783 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_1 : entry 369 399 43 9479 89926 8 8 36 144783 101979 1 4 764342 0 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_2 : entry 369 399 43 9479 89926 8 8 36 101979 84100 1 5 642018 0 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_3 : entry 369 399 43 9479 89926 8 8 36 84100 77613 1 5 583335 0 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_5 : entry 369 399 43 9479 89926 8 8 36 77613 71236 2 6 560517 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_6 : entry 369 399 43 9479 89926 8 8 36 71236 65168 2 6 537136 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_7 : entry 369 399 43 9479 89926 8 8 36 65168 59650 2 6 513895 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_8 : entry 369 399 43 9479 89926 8 8 36 59650 54771 2 6 491801 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_9 : entry 369 399 43 9479 89926 8 8 36 54771 50797 2 7 471399 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_10 : entry 369 399 43 9479 89926 8 8 36 50797 47707 2 7 454098 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_11 : entry 369 399 43 9479 89926 8 8 36 47707 45527 2 7 440173 0 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_13 : entry 369 399 43 9479 89926 8 8 36 45527 33715 2 7 430076 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_14 : entry 369 399 43 9479 89926 8 8 36 33715 26125 2 7 370567 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_15 : entry 369 399 43 9479 89926 8 8 36 26125 21607 2 7 326599 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_16 : entry 369 399 43 9479 89926 8 8 36 21607 18922 2 7 297321 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_17 : entry 369 399 43 9479 89926 8 8 36 18922 16407 2 7 278449 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_18 : entry 369 399 43 9479 89926 8 8 36 16407 13770 2 7 259514 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_19 : entry 369 399 43 9479 89926 8 8 36 13770 11071 2 7 238026 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_20 : entry 369 399 43 9479 89926 8 8 36 11071 8181 2 7 213772 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_21 : entry 369 399 43 9479 89926 8 8 36 8181 5175 2 7 184232 0 42402 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_22 : entry 369 399 43 9479 89926 8 8 36 5175 0 3 7 147209 0 42402 = true := by
  decide +kernel

private theorem chainMini8v36h43n369m399_13 : ChainAt 369 399 43 9479 89926 8 8 36 45527 0 42402 :=
  ChainAt.cons partMini8v36h43n369m399_13 (ChainAt.cons partMini8v36h43n369m399_14 (ChainAt.cons partMini8v36h43n369m399_15 (ChainAt.cons partMini8v36h43n369m399_16 (ChainAt.cons partMini8v36h43n369m399_17 (ChainAt.cons partMini8v36h43n369m399_18 (ChainAt.cons partMini8v36h43n369m399_19 (ChainAt.cons partMini8v36h43n369m399_20 (ChainAt.cons partMini8v36h43n369m399_21 (ChainAt.endAt partMini8v36h43n369m399_22)))))))))

private theorem partMini8v36h43n369m399_23 : entry 369 399 43 9479 89926 8 8 36 45527 39681 2 7 360541 42402 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_24 : entry 369 399 43 9479 89926 8 8 36 39681 35213 2 7 320905 42402 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_25 : entry 369 399 43 9479 89926 8 8 36 35213 30289 2 7 286248 42402 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_26 : entry 369 399 43 9479 89926 8 8 36 30289 24977 2 7 241057 42402 84805 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_27 : entry 369 399 43 9479 89926 8 8 36 24977 19038 2 7 175744 42402 84805 = true := by
  decide +kernel

private theorem chainMini8v36h43n369m399_28 : ChainAt 369 399 43 9479 89926 8 8 36 19038 42402 84805 :=
  ChainAt.close (by decide +kernel : min 84805 (Maple.exteriorCost 19038) < 42402)

private theorem chainMini8v36h43n369m399_23 : ChainAt 369 399 43 9479 89926 8 8 36 45527 42402 84805 :=
  ChainAt.cons partMini8v36h43n369m399_23 (ChainAt.cons partMini8v36h43n369m399_24 (ChainAt.cons partMini8v36h43n369m399_25 (ChainAt.cons partMini8v36h43n369m399_26 (ChainAt.cons partMini8v36h43n369m399_27 (chainMini8v36h43n369m399_28)))))

private theorem chainMini8v36h43n369m399_12 : ChainAt 369 399 43 9479 89926 8 8 36 45527 0 84805 :=
  ChainAt.split (mid:=42402) (chainMini8v36h43n369m399_13) (chainMini8v36h43n369m399_23)

private theorem partMini8v36h43n369m399_29 : entry 369 399 43 9479 89926 8 8 36 77613 71999 1 6 472891 84805 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_30 : entry 369 399 43 9479 89926 8 8 36 71999 67601 2 7 442509 84805 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_31 : entry 369 399 43 9479 89926 8 8 36 67601 61879 2 7 416752 84805 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_32 : entry 369 399 43 9479 89926 8 8 36 61879 54505 2 7 379855 84805 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_33 : entry 369 399 43 9479 89926 8 8 36 54505 45518 2 7 323940 84805 1000000 = true := by
  decide +kernel

private theorem partMini8v36h43n369m399_34 : entry 369 399 43 9479 89926 8 8 36 45518 34822 2 7 228332 84805 1000000 = true := by
  decide +kernel

private theorem chainMini8v36h43n369m399_35 : ChainAt 369 399 43 9479 89926 8 8 36 34822 84805 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 34822) < 84805)

private theorem chainMini8v36h43n369m399_4 : ChainAt 369 399 43 9479 89926 8 8 36 77613 0 1000000 :=
  ChainAt.split (mid:=84805) (ChainAt.cons partMini8v36h43n369m399_5 (ChainAt.cons partMini8v36h43n369m399_6 (ChainAt.cons partMini8v36h43n369m399_7 (ChainAt.cons partMini8v36h43n369m399_8 (ChainAt.cons partMini8v36h43n369m399_9 (ChainAt.cons partMini8v36h43n369m399_10 (ChainAt.cons partMini8v36h43n369m399_11 (chainMini8v36h43n369m399_12)))))))) (ChainAt.cons partMini8v36h43n369m399_29 (ChainAt.cons partMini8v36h43n369m399_30 (ChainAt.cons partMini8v36h43n369m399_31 (ChainAt.cons partMini8v36h43n369m399_32 (ChainAt.cons partMini8v36h43n369m399_33 (ChainAt.cons partMini8v36h43n369m399_34 (chainMini8v36h43n369m399_35)))))))

theorem coverMini8v36h43n369m399 : Covers 369 399 43 9479 89926 8 8 36 :=
  ChainAt.cons partMini8v36h43n369m399_0 (ChainAt.cons partMini8v36h43n369m399_1 (ChainAt.cons partMini8v36h43n369m399_2 (ChainAt.cons partMini8v36h43n369m399_3 (chainMini8v36h43n369m399_4))))

private theorem gainMini8v36h43n369m399 : WorstPoint.Gram.checkGain false 8 11467 369 31 = true := by
  decide +kernel

private theorem tollMini8v36h43n369m399 : PairRay.CrestPrime.toll 369 399 8 399 ≤ 9479*369 := by
  decide +kernel

theorem rangeMini8v36h43n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 8 ≤ Y.card) (hY : Y.card ≤ 8) (hb : 36 ≤ B.card) (hB : B.card ≤ 43) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=8) (H:=8) (p:=9479) (L:=89926) (m:=43) (v:=36) (P:=11467)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini8v36h43n369m399 (by decide) gainMini8v36h43n369m399
    (by decide) (by decide) coverMini8v36h43n369m399

end Conjectures.Erdos272.ShortBound.Skerry
