module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 30 to 31. -/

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


private theorem part_0 : entry 300 319 31 8 8 30 996975 1162013 88865 254000 155356 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 31 8 8 30 996975 1162013 88865 155356 107013 0 3 791639 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 31 8 8 30 996975 1162013 88865 107013 83687 0 5 657591 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 31 8 8 30 996975 1162013 88865 83687 73380 0 5 581909 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 31 8 8 30 996975 1162013 88865 73380 70030 0 6 545109 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 31 8 8 30 996975 1162013 88865 70030 66253 0 6 532598 0 75772 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 31 8 8 30 996975 1162013 88865 66253 55060 2 6 518128 0 37886 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 31 8 8 30 996975 1162013 88865 55060 46216 2 6 472632 0 37886 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 31 8 8 30 996975 1162013 88865 46216 40127 2 6 433293 0 37886 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 31 8 8 30 996975 1162013 88865 40127 36089 2 7 403969 0 37886 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 31 8 8 30 996975 1162013 88865 36089 0 2 7 383277 0 37886 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 55060 0 37886 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem part_13 : entry 300 319 31 8 8 30 996975 1162013 88865 66253 61265 2 6 477884 37886 75772 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 31 8 8 30 996975 1162013 88865 61265 57377 2 6 454407 37886 75772 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 31 8 8 30 996975 1162013 88865 57377 54134 2 6 435138 37886 75772 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 31 8 8 30 996975 1162013 88865 54134 51795 2 6 418314 37886 75772 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 31 8 8 30 996975 1162013 88865 51795 49938 2 6 405697 37886 75772 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 31 8 8 30 996975 1162013 88865 49938 48530 2 6 395361 37886 75772 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 31 8 8 30 996975 1162013 88865 48530 43870 2 6 387318 37886 56829 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 31 8 8 30 996975 1162013 88865 43870 40354 2 6 359251 37886 56829 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 31 8 8 30 996975 1162013 88865 40354 37861 2 6 336313 37886 56829 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 31 8 8 30 996975 1162013 88865 37861 0 2 7 318903 37886 56829 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 31 8 8 30 996975 1162013 88865 48530 45221 2 6 349458 56829 75772 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 31 8 8 30 996975 1162013 88865 45221 42763 2 6 325598 56829 75772 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 31 8 8 30 996975 1162013 88865 42763 40981 2 6 306382 56829 75772 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 31 8 8 30 996975 1162013 88865 40981 39575 2 7 291455 56829 75772 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 31 8 8 30 996975 1162013 88865 39575 0 2 7 278959 56829 75772 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 48530 37886 75772 :=
  ChainAt.split (mid:=56829) (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.endAt part_23)))) (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.endAt part_28)))))

private theorem chain_14 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 61265 37886 75772 :=
  ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19)))))

private theorem chain_7 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 66253 0 75772 :=
  ChainAt.split (mid:=37886) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_13 (chain_14))

private theorem part_29 : entry 300 319 31 8 8 30 996975 1162013 88865 70030 65045 0 6 445600 75772 1000000 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 31 8 8 30 996975 1162013 88865 65045 62955 0 6 417304 75772 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 31 8 8 30 996975 1162013 88865 62955 59690 2 6 404710 75772 105399 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 31 8 8 30 996975 1162013 88865 59690 57041 2 6 383996 75772 105399 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 31 8 8 30 996975 1162013 88865 57041 54924 2 6 366093 75772 105399 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 31 8 8 30 996975 1162013 88865 54924 53325 2 6 350940 75772 105399 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 31 8 8 30 996975 1162013 88865 53325 51939 2 7 338909 75772 105399 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 31 8 8 30 996975 1162013 88865 51939 48033 2 7 328011 75772 90585 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 31 8 8 30 996975 1162013 88865 48033 44789 2 7 294349 75772 90585 = true := by
  decide +kernel

private theorem part_40 : entry 300 319 31 8 8 30 996975 1162013 88865 44789 42148 2 7 261736 75772 90585 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 31 8 8 30 996975 1162013 88865 42148 0 2 7 230068 75772 90585 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 31 8 8 30 996975 1162013 88865 51939 46187 2 7 280445 90585 105399 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 31 8 8 30 996975 1162013 88865 46187 0 2 7 202472 90585 105399 = true := by
  decide +kernel

private theorem chain_37 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 51939 75772 105399 :=
  ChainAt.split (mid:=90585) (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.endAt part_41)))) (ChainAt.cons part_42 (ChainAt.endAt part_43))

private theorem chain_32 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 62955 75772 105399 :=
  ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (chain_37)))))

private theorem part_44 : entry 300 319 31 8 8 30 996975 1162013 88865 62955 57203 0 6 337056 105399 1000000 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 31 8 8 30 996975 1162013 88865 57203 51226 2 7 279388 105399 1000000 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 31 8 8 30 996975 1162013 88865 51226 0 2 7 180948 105399 1000000 = true := by
  decide +kernel

private theorem chain_44 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 62955 105399 1000000 :=
  ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.endAt part_46))

private theorem chain_31 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 62955 75772 1000000 :=
  ChainAt.split (mid:=105399) (chain_32) (chain_44)

private theorem chain_5 : ChainAt 300 319 31 8 8 30 996975 1162013 88865 70030 0 1000000 :=
  ChainAt.split (mid:=75772) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_29 (ChainAt.cons part_30 (chain_31)))

private theorem covered : Covers 300 319 31 8 8 30 996975 1162013 88865 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 8 31 30 996975 1162013 88865 20 = true := by
  decide +kernel

theorem closeK8H30B31N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 30 ≤ B.card) (hu : B.card ≤ 31) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 30) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
