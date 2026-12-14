module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 8 to 8 and 41 to 43. -/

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


private theorem part_0 : entry 304 309 43 8 8 41 964525 1115696 125564 254000 162112 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 43 8 8 41 964525 1115696 125564 162112 118984 0 4 808597 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 43 8 8 41 964525 1115696 125564 118984 104131 0 6 693216 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 43 8 8 41 964525 1115696 125564 104131 99232 0 6 648721 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 304 309 43 8 8 41 964525 1115696 125564 99232 97925 0 6 633357 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 304 309 43 8 8 41 964525 1115696 125564 97925 94372 0 7 629194 0 110032 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 43 8 8 41 964525 1115696 125564 94372 82279 2 7 617735 0 55016 = true := by
  decide +kernel

private theorem part_9 : entry 304 309 43 8 8 41 964525 1115696 125564 82279 71015 2 8 577021 0 55016 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 43 8 8 41 964525 1115696 125564 71015 0 2 8 536307 0 55016 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 82279 0 55016 :=
  ChainAt.cons part_9 (ChainAt.endAt part_10)

private theorem part_11 : entry 304 309 43 8 8 41 964525 1115696 125564 94372 91139 2 7 578430 55016 110032 = true := by
  decide +kernel

private theorem part_12 : entry 304 309 43 8 8 41 964525 1115696 125564 91139 88655 2 7 565845 55016 110032 = true := by
  decide +kernel

private theorem part_13 : entry 304 309 43 8 8 41 964525 1115696 125564 88655 85970 2 7 555960 55016 110032 = true := by
  decide +kernel

private theorem part_14 : entry 304 309 43 8 8 41 964525 1115696 125564 85970 83237 2 7 545048 55016 110032 = true := by
  decide +kernel

private theorem part_15 : entry 304 309 43 8 8 41 964525 1115696 125564 83237 80554 2 7 533685 55016 110032 = true := by
  decide +kernel

private theorem part_16 : entry 304 309 43 8 8 41 964525 1115696 125564 80554 78017 2 7 522259 55016 110032 = true := by
  decide +kernel

private theorem part_17 : entry 304 309 43 8 8 41 964525 1115696 125564 78017 75778 2 7 511189 55016 110032 = true := by
  decide +kernel

private theorem part_18 : entry 304 309 43 8 8 41 964525 1115696 125564 75778 74199 2 7 501190 55016 110032 = true := by
  decide +kernel

private theorem part_19 : entry 304 309 43 8 8 41 964525 1115696 125564 74199 72688 2 7 494000 55016 110032 = true := by
  decide +kernel

private theorem part_21 : entry 304 309 43 8 8 41 964525 1115696 125564 72688 64216 2 7 487007 55016 82524 = true := by
  decide +kernel

private theorem part_22 : entry 304 309 43 8 8 41 964525 1115696 125564 64216 0 2 7 445466 55016 82524 = true := by
  decide +kernel

private theorem part_23 : entry 304 309 43 8 8 41 964525 1115696 125564 72688 68317 2 7 449884 82524 110032 = true := by
  decide +kernel

private theorem part_24 : entry 304 309 43 8 8 41 964525 1115696 125564 68317 65047 2 7 425020 82524 110032 = true := by
  decide +kernel

private theorem part_25 : entry 304 309 43 8 8 41 964525 1115696 125564 65047 0 2 7 405155 82524 110032 = true := by
  decide +kernel

private theorem chain_24 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 68317 82524 110032 :=
  ChainAt.cons part_24 (ChainAt.endAt part_25)

private theorem chain_20 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 72688 55016 110032 :=
  ChainAt.split (mid:=82524) (ChainAt.cons part_21 (ChainAt.endAt part_22)) (ChainAt.cons part_23 (chain_24))

private theorem chain_12 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 91139 55016 110032 :=
  ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (chain_20))))))))

private theorem chain_7 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 94372 0 110032 :=
  ChainAt.split (mid:=55016) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_11 (chain_12))

private theorem part_26 : entry 304 309 43 8 8 41 964525 1115696 125564 97925 93234 0 7 542019 110032 1000000 = true := by
  decide +kernel

private theorem part_27 : entry 304 309 43 8 8 41 964525 1115696 125564 93234 91632 0 7 519543 110032 1000000 = true := by
  decide +kernel

private theorem part_29 : entry 304 309 43 8 8 41 964525 1115696 125564 91632 88562 2 7 511576 110032 157061 = true := by
  decide +kernel

private theorem part_30 : entry 304 309 43 8 8 41 964525 1115696 125564 88562 85954 2 7 495847 110032 157061 = true := by
  decide +kernel

private theorem part_31 : entry 304 309 43 8 8 41 964525 1115696 125564 85954 83679 2 7 481957 110032 157061 = true := by
  decide +kernel

private theorem part_32 : entry 304 309 43 8 8 41 964525 1115696 125564 83679 81684 2 7 469399 110032 157061 = true := by
  decide +kernel

private theorem part_33 : entry 304 309 43 8 8 41 964525 1115696 125564 81684 79887 2 7 458010 110032 157061 = true := by
  decide +kernel

private theorem part_34 : entry 304 309 43 8 8 41 964525 1115696 125564 79887 78669 2 7 447419 110032 157061 = true := by
  decide +kernel

private theorem part_36 : entry 304 309 43 8 8 41 964525 1115696 125564 78669 73304 2 7 440045 110032 133546 = true := by
  decide +kernel

private theorem part_37 : entry 304 309 43 8 8 41 964525 1115696 125564 73304 69001 2 7 405358 110032 133546 = true := by
  decide +kernel

private theorem part_38 : entry 304 309 43 8 8 41 964525 1115696 125564 69001 0 2 7 374225 110032 133546 = true := by
  decide +kernel

private theorem part_39 : entry 304 309 43 8 8 41 964525 1115696 125564 78669 72005 2 7 392651 133546 157061 = true := by
  decide +kernel

private theorem part_40 : entry 304 309 43 8 8 41 964525 1115696 125564 72005 0 2 7 333763 133546 157061 = true := by
  decide +kernel

private theorem chain_35 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 78669 110032 157061 :=
  ChainAt.split (mid:=133546) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.endAt part_38))) (ChainAt.cons part_39 (ChainAt.endAt part_40))

private theorem chain_29 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 91632 110032 157061 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))))))

private theorem part_41 : entry 304 309 43 8 8 41 964525 1115696 125564 91632 86367 0 7 438018 157061 1000000 = true := by
  decide +kernel

private theorem part_42 : entry 304 309 43 8 8 41 964525 1115696 125564 86367 80897 2 7 397069 157061 1000000 = true := by
  decide +kernel

private theorem part_43 : entry 304 309 43 8 8 41 964525 1115696 125564 80897 73910 2 7 345150 157061 1000000 = true := by
  decide +kernel

private theorem part_44 : entry 304 309 43 8 8 41 964525 1115696 125564 73910 0 2 8 239048 157061 1000000 = true := by
  decide +kernel

private theorem chain_41 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 91632 157061 1000000 :=
  ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.endAt part_44)))

private theorem chain_28 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 91632 110032 1000000 :=
  ChainAt.split (mid:=157061) (chain_29) (chain_41)

private theorem chain_5 : ChainAt 304 309 43 8 8 41 964525 1115696 125564 97925 0 1000000 :=
  ChainAt.split (mid:=110032) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28)))

private theorem covered : Covers 304 309 43 8 8 41 964525 1115696 125564 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 304 8 43 41 964525 1115696 125564 6 = true := by
  decide +kernel

theorem closeK8H41B43N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
