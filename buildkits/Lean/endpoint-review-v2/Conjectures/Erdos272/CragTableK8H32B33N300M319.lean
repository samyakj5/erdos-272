module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 32 to 33. -/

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


private theorem part_0 : entry 300 319 33 8 8 32 991070 1146802 94476 254000 157035 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 33 8 8 32 991070 1146802 94476 157035 109162 0 3 795887 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 33 8 8 32 991070 1146802 94476 109162 87590 0 5 664128 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 33 8 8 32 991070 1146802 94476 87590 78637 0 5 595247 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 33 8 8 32 991070 1146802 94476 78637 75971 0 5 564180 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 33 8 8 32 991070 1146802 94476 75971 72281 0 6 554591 0 82832 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 33 8 8 32 991070 1146802 94476 72281 63192 2 6 541037 0 41416 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 33 8 8 32 991070 1146802 94476 63192 54873 2 7 506095 0 41416 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 33 8 8 32 991070 1146802 94476 54873 48649 2 7 471834 0 41416 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 33 8 8 32 991070 1146802 94476 48649 44253 2 7 444465 0 41416 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 33 8 8 32 991070 1146802 94476 44253 41085 2 7 424062 0 41416 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 33 8 8 32 991070 1146802 94476 41085 0 2 7 408723 0 41416 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 63192 0 41416 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.endAt part_13))))

private theorem part_14 : entry 300 319 33 8 8 32 991070 1146802 94476 72281 69445 0 6 500829 41416 82832 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 33 8 8 32 991070 1146802 94476 69445 66958 2 6 488218 41416 82832 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 33 8 8 32 991070 1146802 94476 66958 64688 2 6 476856 41416 82832 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 33 8 8 32 991070 1146802 94476 64688 62705 2 6 466219 41416 82832 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 33 8 8 32 991070 1146802 94476 62705 61349 2 6 456701 41416 82832 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 33 8 8 32 991070 1146802 94476 61349 60016 2 6 450064 41416 82832 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 33 8 8 32 991070 1146802 94476 60016 54250 2 6 443432 41416 62124 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 33 8 8 32 991070 1146802 94476 54250 50324 2 6 413374 41416 62124 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 33 8 8 32 991070 1146802 94476 50324 47594 2 6 391419 41416 62124 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 33 8 8 32 991070 1146802 94476 47594 45733 2 7 375294 41416 62124 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 33 8 8 32 991070 1146802 94476 45733 44348 2 7 363836 41416 62124 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 33 8 8 32 991070 1146802 94476 44348 40686 2 7 355033 41416 51770 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 33 8 8 32 991070 1146802 94476 40686 0 2 7 330455 41416 51770 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 33 8 8 32 991070 1146802 94476 44348 41965 2 7 331749 51770 62124 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 33 8 8 32 991070 1146802 94476 41965 0 2 7 313948 51770 62124 = true := by
  decide +kernel

private theorem chain_26 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 44348 41416 62124 :=
  ChainAt.split (mid:=51770) (ChainAt.cons part_27 (ChainAt.endAt part_28)) (ChainAt.cons part_29 (ChainAt.endAt part_30))

private theorem chain_25 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 45733 41416 62124 :=
  ChainAt.cons part_25 (chain_26)

private theorem part_31 : entry 300 319 33 8 8 32 991070 1146802 94476 60016 56488 2 6 411400 62124 82832 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 33 8 8 32 991070 1146802 94476 56488 53929 2 6 390364 62124 82832 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 33 8 8 32 991070 1146802 94476 53929 52044 2 6 374210 62124 82832 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 33 8 8 32 991070 1146802 94476 52044 50462 2 6 361748 62124 82832 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 33 8 8 32 991070 1146802 94476 50462 47312 2 7 350869 62124 72478 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 33 8 8 32 991070 1146802 94476 47312 44804 2 7 327869 62124 72478 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 33 8 8 32 991070 1146802 94476 44804 43032 2 7 308002 62124 72478 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 33 8 8 32 991070 1146802 94476 43032 0 2 7 292921 62124 72478 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 33 8 8 32 991070 1146802 94476 50462 47824 2 7 325102 72478 82832 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 33 8 8 32 991070 1146802 94476 47824 45793 2 7 302954 72478 82832 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 33 8 8 32 991070 1146802 94476 45793 0 2 7 284305 72478 82832 = true := by
  decide +kernel

private theorem chain_35 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 50462 62124 82832 :=
  ChainAt.split (mid:=72478) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.endAt part_39)))) (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.endAt part_42)))

private theorem chain_20 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 60016 41416 82832 :=
  ChainAt.split (mid:=62124) (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25))))) (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35)))))

private theorem chain_15 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 69445 41416 82832 :=
  ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (chain_20)))))

private theorem chain_7 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 72281 0 82832 :=
  ChainAt.split (mid:=41416) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_14 (chain_15))

private theorem part_43 : entry 300 319 33 8 8 32 991070 1146802 94476 75971 71101 0 6 467062 82832 1000000 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 33 8 8 32 991070 1146802 94476 71101 69209 0 6 440569 82832 1000000 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 33 8 8 32 991070 1146802 94476 69209 67314 0 6 429726 82832 116221 = true := by
  decide +kernel

private theorem part_48 : entry 300 319 33 8 8 32 991070 1146802 94476 67314 62790 2 7 418511 82832 99526 = true := by
  decide +kernel

private theorem part_49 : entry 300 319 33 8 8 32 991070 1146802 94476 62790 59139 2 7 390070 82832 99526 = true := by
  decide +kernel

private theorem part_50 : entry 300 319 33 8 8 32 991070 1146802 94476 59139 55905 2 7 365009 82832 99526 = true := by
  decide +kernel

private theorem part_51 : entry 300 319 33 8 8 32 991070 1146802 94476 55905 53355 2 7 340759 82832 99526 = true := by
  decide +kernel

private theorem part_52 : entry 300 319 33 8 8 32 991070 1146802 94476 53355 51231 2 7 319870 82832 99526 = true := by
  decide +kernel

private theorem part_53 : entry 300 319 33 8 8 32 991070 1146802 94476 51231 49631 2 7 300925 82832 99526 = true := by
  decide +kernel

private theorem part_54 : entry 300 319 33 8 8 32 991070 1146802 94476 49631 48312 2 7 285468 82832 99526 = true := by
  decide +kernel

private theorem part_56 : entry 300 319 33 8 8 32 991070 1146802 94476 48312 0 2 7 271761 82832 91179 = true := by
  decide +kernel

private theorem part_57 : entry 300 319 33 8 8 32 991070 1146802 94476 48312 0 2 7 233091 91179 99526 = true := by
  decide +kernel

private theorem chain_55 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 48312 82832 99526 :=
  ChainAt.split (mid:=91179) (ChainAt.endAt part_56) (ChainAt.endAt part_57)

private theorem part_58 : entry 300 319 33 8 8 32 991070 1146802 94476 67314 61312 2 6 385897 99526 116221 = true := by
  decide +kernel

private theorem part_59 : entry 300 319 33 8 8 32 991070 1146802 94476 61312 56339 2 7 339718 99526 116221 = true := by
  decide +kernel

private theorem part_60 : entry 300 319 33 8 8 32 991070 1146802 94476 56339 52103 2 7 293148 99526 116221 = true := by
  decide +kernel

private theorem part_61 : entry 300 319 33 8 8 32 991070 1146802 94476 52103 0 2 7 241660 99526 116221 = true := by
  decide +kernel

private theorem chain_47 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 67314 82832 116221 :=
  ChainAt.split (mid:=99526) (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (chain_55)))))))) (ChainAt.cons part_58 (ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.endAt part_61))))

private theorem chain_46 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 69209 82832 116221 :=
  ChainAt.cons part_46 (chain_47)

private theorem part_62 : entry 300 319 33 8 8 32 991070 1146802 94476 69209 63200 0 7 360182 116221 1000000 = true := by
  decide +kernel

private theorem part_63 : entry 300 319 33 8 8 32 991070 1146802 94476 63200 58837 2 7 303581 116221 1000000 = true := by
  decide +kernel

private theorem part_64 : entry 300 319 33 8 8 32 991070 1146802 94476 58837 52980 2 7 247670 116221 1000000 = true := by
  decide +kernel

private theorem chain_65 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 52980 116221 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 52980) < 116221)

private theorem chain_62 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 69209 116221 1000000 :=
  ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (chain_65)))

private theorem chain_45 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 69209 82832 1000000 :=
  ChainAt.split (mid:=116221) (chain_46) (chain_62)

private theorem chain_5 : ChainAt 300 319 33 8 8 32 991070 1146802 94476 75971 0 1000000 :=
  ChainAt.split (mid:=82832) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_43 (ChainAt.cons part_44 (chain_45)))

private theorem covered : Covers 300 319 33 8 8 32 991070 1146802 94476 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 33 32 991070 1146802 94476 20 = true := by
  decide +kernel

theorem closeK8H32B33N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 32 ≤ B.card) (hu : B.card ≤ 33) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 32) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
