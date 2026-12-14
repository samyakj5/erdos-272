module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 8 to 8 and 45 to 46. -/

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


private theorem part_0 : entry 300 303 46 8 8 45 953764 1082102 136239 254000 166027 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 46 8 8 45 953764 1082102 136239 166027 125257 0 5 818263 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 46 8 8 45 953764 1082102 136239 125257 116065 0 5 711168 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 46 8 8 45 953764 1082102 136239 116065 110365 0 6 684701 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 303 46 8 8 45 953764 1082102 136239 110365 108734 0 7 667759 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 303 46 8 8 45 953764 1082102 136239 108734 104933 0 7 662831 0 124147 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 46 8 8 45 953764 1082102 136239 104933 95212 0 8 651202 0 62073 = true := by
  decide +kernel

private theorem part_9 : entry 300 303 46 8 8 45 953764 1082102 136239 95212 86693 2 8 620463 0 62073 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 46 8 8 45 953764 1082102 136239 86693 79009 2 8 592208 0 62073 = true := by
  decide +kernel

private theorem part_11 : entry 300 303 46 8 8 45 953764 1082102 136239 79009 0 2 8 565505 0 62073 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 95212 0 62073 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.endAt part_11))

private theorem part_12 : entry 300 303 46 8 8 45 953764 1082102 136239 104933 102366 0 7 612618 62073 124147 = true := by
  decide +kernel

private theorem part_14 : entry 300 303 46 8 8 45 953764 1082102 136239 102366 93773 2 8 603154 62073 93110 = true := by
  decide +kernel

private theorem part_15 : entry 300 303 46 8 8 45 953764 1082102 136239 93773 84996 2 8 570184 62073 93110 = true := by
  decide +kernel

private theorem part_16 : entry 300 303 46 8 8 45 953764 1082102 136239 84996 77844 2 8 534120 62073 93110 = true := by
  decide +kernel

private theorem part_17 : entry 300 303 46 8 8 45 953764 1082102 136239 77844 71752 2 8 502538 62073 93110 = true := by
  decide +kernel

private theorem part_18 : entry 300 303 46 8 8 45 953764 1082102 136239 71752 0 2 8 473715 62073 93110 = true := by
  decide +kernel

private theorem part_19 : entry 300 303 46 8 8 45 953764 1082102 136239 102366 98890 2 7 578018 93110 124147 = true := by
  decide +kernel

private theorem part_20 : entry 300 303 46 8 8 45 953764 1082102 136239 98890 95455 2 7 563359 93110 124147 = true := by
  decide +kernel

private theorem part_21 : entry 300 303 46 8 8 45 953764 1082102 136239 95455 92185 2 7 548406 93110 124147 = true := by
  decide +kernel

private theorem part_22 : entry 300 303 46 8 8 45 953764 1082102 136239 92185 89200 2 7 533697 93110 124147 = true := by
  decide +kernel

private theorem part_23 : entry 300 303 46 8 8 45 953764 1082102 136239 89200 85944 2 7 519823 93110 124147 = true := by
  decide +kernel

private theorem part_24 : entry 300 303 46 8 8 45 953764 1082102 136239 85944 83205 2 7 504152 93110 124147 = true := by
  decide +kernel

private theorem part_25 : entry 300 303 46 8 8 45 953764 1082102 136239 83205 80926 2 7 490487 93110 124147 = true := by
  decide +kernel

private theorem part_26 : entry 300 303 46 8 8 45 953764 1082102 136239 80926 78954 2 8 478745 93110 124147 = true := by
  decide +kernel

private theorem part_27 : entry 300 303 46 8 8 45 953764 1082102 136239 78954 77718 2 7 468285 93110 124147 = true := by
  decide +kernel

private theorem part_29 : entry 300 303 46 8 8 45 953764 1082102 136239 77718 73708 2 8 461577 93110 108628 = true := by
  decide +kernel

private theorem part_30 : entry 300 303 46 8 8 45 953764 1082102 136239 73708 70518 2 8 438908 93110 108628 = true := by
  decide +kernel

private theorem part_31 : entry 300 303 46 8 8 45 953764 1082102 136239 70518 0 2 8 419742 93110 108628 = true := by
  decide +kernel

private theorem part_32 : entry 300 303 46 8 8 45 953764 1082102 136239 77718 74338 2 8 436641 108628 124147 = true := by
  decide +kernel

private theorem part_33 : entry 300 303 46 8 8 45 953764 1082102 136239 74338 71953 2 8 415106 108628 124147 = true := by
  decide +kernel

private theorem part_34 : entry 300 303 46 8 8 45 953764 1082102 136239 71953 0 2 8 398940 108628 124147 = true := by
  decide +kernel

private theorem chain_28 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 77718 93110 124147 :=
  ChainAt.split (mid:=108628) (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.endAt part_31))) (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.endAt part_34)))

private theorem chain_13 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 102366 62073 124147 :=
  ChainAt.split (mid:=93110) (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.endAt part_18))))) (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28))))))))))

private theorem chain_7 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 104933 0 124147 :=
  ChainAt.split (mid:=62073) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_12 (chain_13))

private theorem part_35 : entry 300 303 46 8 8 45 953764 1082102 136239 108734 103731 0 7 576986 124147 1000000 = true := by
  decide +kernel

private theorem part_36 : entry 300 303 46 8 8 45 953764 1082102 136239 103731 102223 0 7 554146 124147 1000000 = true := by
  decide +kernel

private theorem part_38 : entry 300 303 46 8 8 45 953764 1082102 136239 102223 100514 0 7 547018 124147 177656 = true := by
  decide +kernel

private theorem part_40 : entry 300 303 46 8 8 45 953764 1082102 136239 100514 96201 2 8 538790 124147 150901 = true := by
  decide +kernel

private theorem part_41 : entry 300 303 46 8 8 45 953764 1082102 136239 96201 91803 2 8 517254 124147 150901 = true := by
  decide +kernel

private theorem part_42 : entry 300 303 46 8 8 45 953764 1082102 136239 91803 88156 2 8 493993 124147 150901 = true := by
  decide +kernel

private theorem part_43 : entry 300 303 46 8 8 45 953764 1082102 136239 88156 84836 2 8 473520 124147 150901 = true := by
  decide +kernel

private theorem part_44 : entry 300 303 46 8 8 45 953764 1082102 136239 84836 82160 2 8 453767 124147 150901 = true := by
  decide +kernel

private theorem part_45 : entry 300 303 46 8 8 45 953764 1082102 136239 82160 79786 2 8 436930 124147 150901 = true := by
  decide +kernel

private theorem part_46 : entry 300 303 46 8 8 45 953764 1082102 136239 79786 77933 2 8 421186 124147 150901 = true := by
  decide +kernel

private theorem part_47 : entry 300 303 46 8 8 45 953764 1082102 136239 77933 76391 2 8 408285 124147 150901 = true := by
  decide +kernel

private theorem part_48 : entry 300 303 46 8 8 45 953764 1082102 136239 76391 75166 2 8 397078 124147 150901 = true := by
  decide +kernel

private theorem part_50 : entry 300 303 46 8 8 45 953764 1082102 136239 75166 0 2 8 387832 124147 137524 = true := by
  decide +kernel

private theorem part_51 : entry 300 303 46 8 8 45 953764 1082102 136239 75166 0 2 8 351877 137524 150901 = true := by
  decide +kernel

private theorem chain_49 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 75166 124147 150901 :=
  ChainAt.split (mid:=137524) (ChainAt.endAt part_50) (ChainAt.endAt part_51)

private theorem chain_48 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 76391 124147 150901 :=
  ChainAt.cons part_48 (chain_49)

private theorem part_52 : entry 300 303 46 8 8 45 953764 1082102 136239 100514 94122 2 7 504985 150901 177656 = true := by
  decide +kernel

private theorem part_53 : entry 300 303 46 8 8 45 953764 1082102 136239 94122 88405 2 7 466417 150901 177656 = true := by
  decide +kernel

private theorem part_54 : entry 300 303 46 8 8 45 953764 1082102 136239 88405 83658 2 8 427346 150901 177656 = true := by
  decide +kernel

private theorem part_55 : entry 300 303 46 8 8 45 953764 1082102 136239 83658 79867 2 8 390034 150901 177656 = true := by
  decide +kernel

private theorem part_56 : entry 300 303 46 8 8 45 953764 1082102 136239 79867 0 2 8 355325 150901 177656 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 100514 124147 177656 :=
  ChainAt.split (mid:=150901) (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (chain_48))))))))) (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.endAt part_56)))))

private theorem chain_38 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 102223 124147 177656 :=
  ChainAt.cons part_38 (chain_39)

private theorem part_57 : entry 300 303 46 8 8 45 953764 1082102 136239 102223 97137 0 7 472781 177656 1000000 = true := by
  decide +kernel

private theorem part_58 : entry 300 303 46 8 8 45 953764 1082102 136239 97137 93911 2 8 435544 177656 1000000 = true := by
  decide +kernel

private theorem part_59 : entry 300 303 46 8 8 45 953764 1082102 136239 93911 89533 2 8 408792 177656 1000000 = true := by
  decide +kernel

private theorem part_60 : entry 300 303 46 8 8 45 953764 1082102 136239 89533 83945 2 8 366413 177656 1000000 = true := by
  decide +kernel

private theorem part_61 : entry 300 303 46 8 8 45 953764 1082102 136239 83945 0 2 8 290670 177656 1000000 = true := by
  decide +kernel

private theorem chain_57 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 102223 177656 1000000 :=
  ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.endAt part_61))))

private theorem chain_37 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 102223 124147 1000000 :=
  ChainAt.split (mid:=177656) (chain_38) (chain_57)

private theorem chain_5 : ChainAt 300 303 46 8 8 45 953764 1082102 136239 108734 0 1000000 :=
  ChainAt.split (mid:=124147) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_35 (ChainAt.cons part_36 (chain_37)))

private theorem covered : Covers 300 303 46 8 8 45 953764 1082102 136239 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 46 45 953764 1082102 136239 4 = true := by
  decide +kernel

theorem closeK8H45B46N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 45 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 45) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
