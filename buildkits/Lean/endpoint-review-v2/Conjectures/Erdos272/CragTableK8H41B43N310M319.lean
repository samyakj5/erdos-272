module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 8 to 8 and 41 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000


private theorem part_0 : entry 310 319 43 8 8 41 966610 1130117 121942 254000 160460 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 43 8 8 41 966610 1130117 121942 160460 115449 0 4 804484 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 43 8 8 41 966610 1130117 121942 115449 100304 0 6 682890 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 43 8 8 41 966610 1130117 121942 100304 95741 0 6 636751 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 310 319 43 8 8 41 966610 1130117 121942 95741 94524 0 6 622175 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 310 319 43 8 8 41 966610 1130117 121942 94524 91215 0 6 618230 0 105696 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 43 8 8 41 966610 1130117 121942 91215 80527 2 7 607371 0 52848 = true := by
  decide +kernel

private theorem part_9 : entry 310 319 43 8 8 41 966610 1130117 121942 80527 70169 2 8 570880 0 52848 = true := by
  decide +kernel

private theorem part_10 : entry 310 319 43 8 8 41 966610 1130117 121942 70169 0 2 8 533123 0 52848 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 80527 0 52848 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 310 319 43 8 8 41 966610 1130117 121942 91215 88898 0 7 568000 52848 105696 = true := by
  decide +kernel

private theorem part_12 : entry 310 319 43 8 8 41 966610 1130117 121942 88898 86485 2 7 558864 52848 105696 = true := by
  decide +kernel

private theorem part_13 : entry 310 319 43 8 8 41 966610 1130117 121942 86485 84723 2 7 549170 52848 105696 = true := by
  decide +kernel

private theorem part_14 : entry 310 319 43 8 8 41 966610 1130117 121942 84723 82741 2 7 541969 52848 105696 = true := by
  decide +kernel

private theorem part_15 : entry 310 319 43 8 8 41 966610 1130117 121942 82741 80532 2 7 533740 52848 105696 = true := by
  decide +kernel

private theorem part_16 : entry 310 319 43 8 8 41 966610 1130117 121942 80532 79031 2 7 524397 52848 105696 = true := by
  decide +kernel

private theorem part_17 : entry 310 319 43 8 8 41 966610 1130117 121942 79031 77349 2 7 517941 52848 105696 = true := by
  decide +kernel

private theorem part_19 : entry 310 319 43 8 8 41 966610 1130117 121942 77349 68616 2 7 510597 52848 79272 = true := by
  decide +kernel

private theorem part_20 : entry 310 319 43 8 8 41 966610 1130117 121942 68616 0 2 7 470382 52848 79272 = true := by
  decide +kernel

private theorem part_21 : entry 310 319 43 8 8 41 966610 1130117 121942 77349 72530 2 7 479010 79272 105696 = true := by
  decide +kernel

private theorem part_22 : entry 310 319 43 8 8 41 966610 1130117 121942 72530 68495 2 7 453902 79272 105696 = true := by
  decide +kernel

private theorem part_23 : entry 310 319 43 8 8 41 966610 1130117 121942 68495 65320 2 7 431491 79272 105696 = true := by
  decide +kernel

private theorem part_24 : entry 310 319 43 8 8 41 966610 1130117 121942 65320 0 2 7 412788 79272 105696 = true := by
  decide +kernel

private theorem chain_18 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 77349 52848 105696 :=
  ChainAt.split (mid:=79272) (ChainAt.cons part_19 (ChainAt.endAt part_20)) (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.endAt part_24))))

private theorem chain_12 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 88898 52848 105696 :=
  ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18))))))

private theorem chain_7 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 91215 0 105696 :=
  ChainAt.split (mid:=52848) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_11 (chain_12))

private theorem part_25 : entry 310 319 43 8 8 41 966610 1130117 121942 94524 90612 0 6 530784 105696 1000000 = true := by
  decide +kernel

private theorem part_27 : entry 310 319 43 8 8 41 966610 1130117 121942 90612 88205 0 7 511805 105696 153614 = true := by
  decide +kernel

private theorem part_29 : entry 310 319 43 8 8 41 966610 1130117 121942 88205 82906 2 7 499671 105696 129655 = true := by
  decide +kernel

private theorem part_30 : entry 310 319 43 8 8 41 966610 1130117 121942 82906 78185 2 7 471527 105696 129655 = true := by
  decide +kernel

private theorem part_31 : entry 310 319 43 8 8 41 966610 1130117 121942 78185 73869 2 7 444470 105696 129655 = true := by
  decide +kernel

private theorem part_32 : entry 310 319 43 8 8 41 966610 1130117 121942 73869 70386 2 7 417666 105696 129655 = true := by
  decide +kernel

private theorem part_33 : entry 310 319 43 8 8 41 966610 1130117 121942 70386 67950 2 7 394204 105696 129655 = true := by
  decide +kernel

private theorem part_34 : entry 310 319 43 8 8 41 966610 1130117 121942 67950 0 2 7 376574 105696 129655 = true := by
  decide +kernel

private theorem part_35 : entry 310 319 43 8 8 41 966610 1130117 121942 88205 81011 2 7 465135 129655 153614 = true := by
  decide +kernel

private theorem part_36 : entry 310 319 43 8 8 41 966610 1130117 121942 81011 74713 2 7 418549 129655 153614 = true := by
  decide +kernel

private theorem part_37 : entry 310 319 43 8 8 41 966610 1130117 121942 74713 0 2 7 370376 129655 153614 = true := by
  decide +kernel

private theorem chain_28 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 88205 105696 153614 :=
  ChainAt.split (mid:=129655) (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.endAt part_34)))))) (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.endAt part_37)))

private theorem part_38 : entry 310 319 43 8 8 41 966610 1130117 121942 90612 84322 0 7 437693 153614 1000000 = true := by
  decide +kernel

private theorem part_39 : entry 310 319 43 8 8 41 966610 1130117 121942 84322 79775 2 7 388589 153614 1000000 = true := by
  decide +kernel

private theorem part_40 : entry 310 319 43 8 8 41 966610 1130117 121942 79775 0 2 7 345281 153614 1000000 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 84322 153614 1000000 :=
  ChainAt.cons part_39 (ChainAt.endAt part_40)

private theorem chain_26 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 90612 105696 1000000 :=
  ChainAt.split (mid:=153614) (ChainAt.cons part_27 (chain_28)) (ChainAt.cons part_38 (chain_39))

private theorem chain_5 : ChainAt 310 319 43 8 8 41 966610 1130117 121942 94524 0 1000000 :=
  ChainAt.split (mid:=105696) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_25 (chain_26))

private theorem covered : Covers 310 319 43 8 8 41 966610 1130117 121942 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 310 8 43 41 966610 1130117 121942 10 = true := by
  decide +kernel

theorem closeK8H41B43N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
