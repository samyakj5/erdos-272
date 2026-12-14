module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 8 to 8 and 41 to 44. -/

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


private theorem part_0 : entry 300 303 44 8 8 41 959382 1097469 130651 254000 164925 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 44 8 8 41 959382 1097469 130651 164925 125139 0 4 815554 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 44 8 8 41 959382 1097469 130651 125139 114588 0 5 710834 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 44 8 8 41 959382 1097469 130651 114588 108119 0 6 680351 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 303 44 8 8 41 959382 1097469 130651 108119 105965 0 6 660964 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 303 44 8 8 41 959382 1097469 130651 105965 101776 0 7 654380 0 120481 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 44 8 8 41 959382 1097469 130651 101776 92689 0 7 641382 0 60240 = true := by
  decide +kernel

private theorem part_9 : entry 300 303 44 8 8 41 959382 1097469 130651 92689 84020 2 7 612232 0 60240 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 44 8 8 41 959382 1097469 130651 84020 76201 2 7 583059 0 60240 = true := by
  decide +kernel

private theorem part_11 : entry 300 303 44 8 8 41 959382 1097469 130651 76201 69399 2 7 555425 0 60240 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 44 8 8 41 959382 1097469 130651 69399 0 2 7 530208 0 60240 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 92689 0 60240 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem part_13 : entry 300 303 44 8 8 41 959382 1097469 130651 101776 98850 0 7 602326 60240 120481 = true := by
  decide +kernel

private theorem part_15 : entry 300 303 44 8 8 41 959382 1097469 130651 98850 91613 2 6 591352 60240 90360 = true := by
  decide +kernel

private theorem part_16 : entry 300 303 44 8 8 41 959382 1097469 130651 91613 84907 2 6 563175 60240 90360 = true := by
  decide +kernel

private theorem part_17 : entry 300 303 44 8 8 41 959382 1097469 130651 84907 79075 2 6 535567 60240 90360 = true := by
  decide +kernel

private theorem part_18 : entry 300 303 44 8 8 41 959382 1097469 130651 79075 74205 2 6 510171 60240 90360 = true := by
  decide +kernel

private theorem part_19 : entry 300 303 44 8 8 41 959382 1097469 130651 74205 70283 2 6 487802 60240 90360 = true := by
  decide +kernel

private theorem part_20 : entry 300 303 44 8 8 41 959382 1097469 130651 70283 67556 2 6 468890 60240 90360 = true := by
  decide +kernel

private theorem part_21 : entry 300 303 44 8 8 41 959382 1097469 130651 67556 65778 2 7 455203 60240 90360 = true := by
  decide +kernel

private theorem part_22 : entry 300 303 44 8 8 41 959382 1097469 130651 65778 64383 2 7 446015 60240 90360 = true := by
  decide +kernel

private theorem part_24 : entry 300 303 44 8 8 41 959382 1097469 130651 64383 0 2 7 438649 60240 75300 = true := by
  decide +kernel

private theorem part_25 : entry 300 303 44 8 8 41 959382 1097469 130651 64383 0 2 7 414197 75300 90360 = true := by
  decide +kernel

private theorem chain_23 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 64383 60240 90360 :=
  ChainAt.split (mid:=75300) (ChainAt.endAt part_24) (ChainAt.endAt part_25)

private theorem part_26 : entry 300 303 44 8 8 41 959382 1097469 130651 98850 94760 2 7 565759 90360 120481 = true := by
  decide +kernel

private theorem part_27 : entry 300 303 44 8 8 41 959382 1097469 130651 94760 90903 2 7 548101 90360 120481 = true := by
  decide +kernel

private theorem part_28 : entry 300 303 44 8 8 41 959382 1097469 130651 90903 86647 2 7 530795 90360 120481 = true := by
  decide +kernel

private theorem part_29 : entry 300 303 44 8 8 41 959382 1097469 130651 86647 83006 2 7 510867 90360 120481 = true := by
  decide +kernel

private theorem part_30 : entry 300 303 44 8 8 41 959382 1097469 130651 83006 79514 2 7 493030 90360 120481 = true := by
  decide +kernel

private theorem part_31 : entry 300 303 44 8 8 41 959382 1097469 130651 79514 76715 2 7 475140 90360 120481 = true := by
  decide +kernel

private theorem part_32 : entry 300 303 44 8 8 41 959382 1097469 130651 76715 74543 2 7 460171 90360 120481 = true := by
  decide +kernel

private theorem part_33 : entry 300 303 44 8 8 41 959382 1097469 130651 74543 72821 2 7 448119 90360 120481 = true := by
  decide +kernel

private theorem part_34 : entry 300 303 44 8 8 41 959382 1097469 130651 72821 71548 2 7 438265 90360 120481 = true := by
  decide +kernel

private theorem part_36 : entry 300 303 44 8 8 41 959382 1097469 130651 71548 67893 2 7 430795 90360 105420 = true := by
  decide +kernel

private theorem part_37 : entry 300 303 44 8 8 41 959382 1097469 130651 67893 65225 2 7 408364 90360 105420 = true := by
  decide +kernel

private theorem part_38 : entry 300 303 44 8 8 41 959382 1097469 130651 65225 0 2 7 390923 90360 105420 = true := by
  decide +kernel

private theorem part_39 : entry 300 303 44 8 8 41 959382 1097469 130651 71548 68842 2 7 402804 105420 120481 = true := by
  decide +kernel

private theorem part_40 : entry 300 303 44 8 8 41 959382 1097469 130651 68842 66716 2 7 383784 105420 120481 = true := by
  decide +kernel

private theorem part_41 : entry 300 303 44 8 8 41 959382 1097469 130651 66716 0 2 7 367863 105420 120481 = true := by
  decide +kernel

private theorem chain_35 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 71548 90360 120481 :=
  ChainAt.split (mid:=105420) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.endAt part_38))) (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.endAt part_41)))

private theorem chain_14 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 98850 60240 120481 :=
  ChainAt.split (mid:=90360) (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (chain_23))))))))) (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))))))))))

private theorem chain_7 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 101776 0 120481 :=
  ChainAt.split (mid:=60240) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_13 (chain_14))

private theorem part_42 : entry 300 303 44 8 8 41 959382 1097469 130651 105965 99442 0 7 568128 120481 1000000 = true := by
  decide +kernel

private theorem part_43 : entry 300 303 44 8 8 41 959382 1097469 130651 99442 97045 0 7 537726 120481 1000000 = true := by
  decide +kernel

private theorem part_45 : entry 300 303 44 8 8 41 959382 1097469 130651 97045 94954 0 7 525977 120481 169146 = true := by
  decide +kernel

private theorem part_46 : entry 300 303 44 8 8 41 959382 1097469 130651 94954 92987 2 7 515440 120481 169146 = true := by
  decide +kernel

private theorem part_47 : entry 300 303 44 8 8 41 959382 1097469 130651 92987 91058 2 7 505262 120481 169146 = true := by
  decide +kernel

private theorem part_48 : entry 300 303 44 8 8 41 959382 1097469 130651 91058 89689 2 7 495010 120481 169146 = true := by
  decide +kernel

private theorem part_49 : entry 300 303 44 8 8 41 959382 1097469 130651 89689 88202 2 7 487559 120481 169146 = true := by
  decide +kernel

private theorem part_50 : entry 300 303 44 8 8 41 959382 1097469 130651 88202 86727 2 7 479289 120481 169146 = true := by
  decide +kernel

private theorem part_52 : entry 300 303 44 8 8 41 959382 1097469 130651 86727 81339 2 7 470891 120481 144813 = true := by
  decide +kernel

private theorem part_53 : entry 300 303 44 8 8 41 959382 1097469 130651 81339 76660 2 7 438315 120481 144813 = true := by
  decide +kernel

private theorem part_54 : entry 300 303 44 8 8 41 959382 1097469 130651 76660 72983 2 7 407000 120481 144813 = true := by
  decide +kernel

private theorem part_55 : entry 300 303 44 8 8 41 959382 1097469 130651 72983 70307 2 7 379717 120481 144813 = true := by
  decide +kernel

private theorem part_56 : entry 300 303 44 8 8 41 959382 1097469 130651 70307 0 2 7 357870 120481 144813 = true := by
  decide +kernel

private theorem chain_55 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 72983 120481 144813 :=
  ChainAt.cons part_55 (ChainAt.endAt part_56)

private theorem part_57 : entry 300 303 44 8 8 41 959382 1097469 130651 86727 81270 2 7 427885 144813 169146 = true := by
  decide +kernel

private theorem part_58 : entry 300 303 44 8 8 41 959382 1097469 130651 81270 76609 2 7 385687 144813 169146 = true := by
  decide +kernel

private theorem part_59 : entry 300 303 44 8 8 41 959382 1097469 130651 76609 0 2 7 342520 144813 169146 = true := by
  decide +kernel

private theorem chain_51 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 86727 120481 169146 :=
  ChainAt.split (mid:=144813) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55)))) (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.endAt part_59)))

private theorem chain_45 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 97045 120481 169146 :=
  ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (chain_51))))))

private theorem part_60 : entry 300 303 44 8 8 41 959382 1097469 130651 97045 92709 0 7 452656 169146 1000000 = true := by
  decide +kernel

private theorem part_61 : entry 300 303 44 8 8 41 959382 1097469 130651 92709 88972 2 7 419775 169146 1000000 = true := by
  decide +kernel

private theorem part_62 : entry 300 303 44 8 8 41 959382 1097469 130651 88972 84040 2 7 387437 169146 1000000 = true := by
  decide +kernel

private theorem part_63 : entry 300 303 44 8 8 41 959382 1097469 130651 84040 77882 2 7 335202 169146 1000000 = true := by
  decide +kernel

private theorem part_64 : entry 300 303 44 8 8 41 959382 1097469 130651 77882 0 2 8 215450 169146 1000000 = true := by
  decide +kernel

private theorem chain_60 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 97045 169146 1000000 :=
  ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.endAt part_64))))

private theorem chain_44 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 97045 120481 1000000 :=
  ChainAt.split (mid:=169146) (chain_45) (chain_60)

private theorem chain_5 : ChainAt 300 303 44 8 8 41 959382 1097469 130651 105965 0 1000000 :=
  ChainAt.split (mid:=120481) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_42 (ChainAt.cons part_43 (chain_44)))

private theorem covered : Covers 300 303 44 8 8 41 959382 1097469 130651 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 44 41 959382 1097469 130651 4 = true := by
  decide +kernel

theorem closeK8H41B44N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 41 ≤ B.card) (hu : B.card ≤ 44) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
