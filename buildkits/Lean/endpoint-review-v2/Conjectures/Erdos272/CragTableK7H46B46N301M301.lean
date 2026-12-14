module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 301 through 301, with avoiders of sizes 7 to 7 and 46 to 46. -/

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


private theorem part_0 : entry 301 301 46 7 7 46 951374 1102581 137062 254000 151238 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 301 301 46 7 7 46 951374 1102581 137062 151238 113145 0 4 781121 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 301 301 46 7 7 46 951374 1102581 137062 113145 102838 0 5 676075 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 301 301 46 7 7 46 951374 1102581 137062 102838 100600 0 5 644702 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 301 301 46 7 7 46 951374 1102581 137062 100600 94921 0 5 637685 0 113477 = true := by
  decide +kernel

private theorem part_7 : entry 301 301 46 7 7 46 951374 1102581 137062 94921 0 0 8 619520 0 56738 = true := by
  decide +kernel

private theorem part_8 : entry 301 301 46 7 7 46 951374 1102581 137062 94921 93469 0 5 579136 56738 113477 = true := by
  decide +kernel

private theorem part_10 : entry 301 301 46 7 7 46 951374 1102581 137062 93469 0 0 8 573511 56738 85107 = true := by
  decide +kernel

private theorem part_12 : entry 301 301 46 7 7 46 951374 1102581 137062 93469 0 0 8 547686 85107 99292 = true := by
  decide +kernel

private theorem part_14 : entry 301 301 46 7 7 46 951374 1102581 137062 93469 0 0 6 532918 99292 106384 = true := by
  decide +kernel

private theorem part_16 : entry 301 301 46 7 7 46 951374 1102581 137062 93469 0 0 6 524960 106384 109930 = true := by
  decide +kernel

private theorem part_17 : entry 301 301 46 7 7 46 951374 1102581 137062 93469 92604 0 5 520819 109930 113477 = true := by
  decide +kernel

private theorem part_18 : entry 301 301 46 7 7 46 951374 1102581 137062 92604 0 0 5 516552 109930 113477 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93469 106384 113477 :=
  ChainAt.split (mid:=109930) (ChainAt.endAt part_16) (ChainAt.cons part_17 (ChainAt.endAt part_18))

private theorem chain_13 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93469 99292 113477 :=
  ChainAt.split (mid:=106384) (ChainAt.endAt part_14) (chain_15)

private theorem chain_11 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93469 85107 113477 :=
  ChainAt.split (mid:=99292) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93469 56738 113477 :=
  ChainAt.split (mid:=85107) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 94921 0 113477 :=
  ChainAt.split (mid:=56738) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_19 : entry 301 301 46 7 7 46 951374 1102581 137062 100600 96674 0 6 550774 113477 1000000 = true := by
  decide +kernel

private theorem part_21 : entry 301 301 46 7 7 46 951374 1102581 137062 96674 94691 0 7 532286 113477 165170 = true := by
  decide +kernel

private theorem part_24 : entry 301 301 46 7 7 46 951374 1102581 137062 94691 93230 0 7 522628 113477 126400 = true := by
  decide +kernel

private theorem part_27 : entry 301 301 46 7 7 46 951374 1102581 137062 93230 92675 0 7 515363 113477 116707 = true := by
  decide +kernel

private theorem part_28 : entry 301 301 46 7 7 46 951374 1102581 137062 92675 92567 0 7 512568 113477 116707 = true := by
  decide +kernel

private theorem part_29 : entry 301 301 46 7 7 46 951374 1102581 137062 92567 92550 0 7 512022 113477 116707 = true := by
  decide +kernel

private theorem part_30 : entry 301 301 46 7 7 46 951374 1102581 137062 92550 92548 0 7 511936 113477 116707 = true := by
  decide +kernel

private theorem part_31 : entry 301 301 46 7 7 46 951374 1102581 137062 92548 92547 0 7 511925 113477 116707 = true := by
  decide +kernel

private theorem part_33 : entry 301 301 46 7 7 46 951374 1102581 137062 92547 0 0 5 511920 113477 115092 = true := by
  decide +kernel

private theorem part_34 : entry 301 301 46 7 7 46 951374 1102581 137062 92547 0 0 7 509898 115092 116707 = true := by
  decide +kernel

private theorem chain_32 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 92547 113477 116707 :=
  ChainAt.split (mid:=115092) (ChainAt.endAt part_33) (ChainAt.endAt part_34)

private theorem part_35 : entry 301 301 46 7 7 46 951374 1102581 137062 93230 92604 0 7 511355 116707 119938 = true := by
  decide +kernel

private theorem part_36 : entry 301 301 46 7 7 46 951374 1102581 137062 92604 0 0 7 508143 116707 119938 = true := by
  decide +kernel

private theorem chain_26 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93230 113477 119938 :=
  ChainAt.split (mid:=116707) (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32)))))) (ChainAt.cons part_35 (ChainAt.endAt part_36))

private theorem part_38 : entry 301 301 46 7 7 46 951374 1102581 137062 93230 92549 0 7 507238 119938 123169 = true := by
  decide +kernel

private theorem part_39 : entry 301 301 46 7 7 46 951374 1102581 137062 92549 0 0 7 503674 119938 123169 = true := by
  decide +kernel

private theorem part_40 : entry 301 301 46 7 7 46 951374 1102581 137062 93230 0 0 8 503004 123169 126400 = true := by
  decide +kernel

private theorem chain_37 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93230 119938 126400 :=
  ChainAt.split (mid:=123169) (ChainAt.cons part_38 (ChainAt.endAt part_39)) (ChainAt.endAt part_40)

private theorem chain_25 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 93230 113477 126400 :=
  ChainAt.split (mid:=119938) (chain_26) (chain_37)

private theorem part_41 : entry 301 301 46 7 7 46 951374 1102581 137062 94691 92502 0 7 506485 126400 139323 = true := by
  decide +kernel

private theorem part_42 : entry 301 301 46 7 7 46 951374 1102581 137062 92502 0 0 8 494680 126400 139323 = true := by
  decide +kernel

private theorem chain_23 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 94691 113477 139323 :=
  ChainAt.split (mid:=126400) (ChainAt.cons part_24 (chain_25)) (ChainAt.cons part_41 (ChainAt.endAt part_42))

private theorem part_43 : entry 301 301 46 7 7 46 951374 1102581 137062 94691 0 0 7 488387 139323 165170 = true := by
  decide +kernel

private theorem chain_22 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 94691 113477 165170 :=
  ChainAt.split (mid:=139323) (chain_23) (ChainAt.endAt part_43)

private theorem part_44 : entry 301 301 46 7 7 46 951374 1102581 137062 96674 0 0 7 457705 165170 1000000 = true := by
  decide +kernel

private theorem chain_20 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 96674 113477 1000000 :=
  ChainAt.split (mid:=165170) (ChainAt.cons part_21 (chain_22)) (ChainAt.endAt part_44)

private theorem chain_4 : ChainAt 301 301 46 7 7 46 951374 1102581 137062 100600 0 1000000 :=
  ChainAt.split (mid:=113477) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_19 (chain_20))

private theorem covered : Covers 301 301 46 7 7 46 951374 1102581 137062 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 301 7 46 46 951374 1102581 137062 1 = true := by
  decide +kernel

theorem closeK7H46B46N301M301 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 301 ≤ n) (hm : n ≤ 301) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 301) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
