module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 12 to 12. -/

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


private theorem part_0 : entry 300 319 12 8 8 12 1055275 1078048 33598 254000 219538 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 12 8 8 12 1055275 1078048 33598 219538 188493 0 2 940432 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 12 8 8 12 1055275 1078048 33598 188493 168142 0 2 871650 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 12 8 8 12 1055275 1078048 33598 168142 148126 0 2 823437 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 12 8 8 12 1055275 1078048 33598 148126 131694 0 2 773077 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 12 8 8 12 1055275 1078048 33598 131694 120016 0 2 729128 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 12 8 8 12 1055275 1078048 33598 120016 102142 0 2 696201 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 12 8 8 12 1055275 1078048 33598 102142 86650 0 2 642528 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 12 8 8 12 1055275 1078048 33598 86650 75603 0 2 592062 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 12 8 8 12 1055275 1078048 33598 75603 69741 0 2 553254 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 12 8 8 12 1055275 1078048 33598 69741 65641 0 3 531505 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 12 8 8 12 1055275 1078048 33598 65641 61258 0 3 515744 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 12 8 8 12 1055275 1078048 33598 61258 57277 0 3 498342 0 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 12 8 8 12 1055275 1078048 33598 57277 54441 0 3 481987 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 12 8 8 12 1055275 1078048 33598 54441 52328 0 3 469986 0 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 12 8 8 12 1055275 1078048 33598 52328 50075 0 3 460841 0 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 12 8 8 12 1055275 1078048 33598 50075 48484 0 3 450883 0 1000000 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 12 8 8 12 1055275 1078048 33598 48484 41120 0 3 443716 0 51095 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 12 8 8 12 1055275 1078048 33598 41120 36928 0 3 408896 0 51095 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 12 8 8 12 1055275 1078048 33598 36928 34744 0 3 387668 0 51095 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 12 8 8 12 1055275 1078048 33598 34744 30866 0 3 376129 0 25547 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 12 8 8 12 1055275 1078048 33598 30866 27682 0 4 354709 0 25547 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 12 8 8 12 1055275 1078048 33598 27682 25173 2 4 336093 0 25547 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 12 8 8 12 1055275 1078048 33598 25173 22467 2 4 320655 0 25547 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 12 8 8 12 1055275 1078048 33598 22467 19352 2 4 303114 0 25547 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 12 8 8 12 1055275 1078048 33598 19352 16128 2 4 281557 0 25547 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 12 8 8 12 1055275 1078048 33598 16128 12859 2 4 257327 0 25547 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 12 8 8 12 1055275 1078048 33598 12859 9468 2 4 230130 0 25547 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 12 8 8 12 1055275 1078048 33598 9468 4388 2 4 197942 0 25547 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 12 8 8 12 1055275 1078048 33598 4388 0 2 4 135818 0 25547 = true := by
  decide +kernel

private theorem chain_29 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 12859 0 25547 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.endAt part_31))

private theorem part_32 : entry 300 319 12 8 8 12 1055275 1078048 33598 34744 31459 0 3 326429 25547 51095 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 12 8 8 12 1055275 1078048 33598 31459 29095 0 4 303462 25547 51095 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 12 8 8 12 1055275 1078048 33598 29095 27101 0 4 285667 25547 51095 = true := by
  decide +kernel

private theorem part_35 : entry 300 319 12 8 8 12 1055275 1078048 33598 27101 25244 0 4 269636 25547 51095 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 12 8 8 12 1055275 1078048 33598 25244 23665 0 4 253681 25547 51095 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 12 8 8 12 1055275 1078048 33598 23665 20997 0 4 239164 25547 51095 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 12 8 8 12 1055275 1078048 33598 20997 17789 2 4 212039 25547 51095 = true := by
  decide +kernel

private theorem part_39 : entry 300 319 12 8 8 12 1055275 1078048 33598 17789 11527 2 4 172807 25547 51095 = true := by
  decide +kernel

private theorem chain_40 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 11527 25547 51095 :=
  ChainAt.close (by decide +kernel : min 51095 (Maple.exteriorCost 11527) < 25547)

private theorem chain_39 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 17789 25547 51095 :=
  ChainAt.cons part_39 (chain_40)

private theorem chain_21 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 34744 0 51095 :=
  ChainAt.split (mid:=25547) (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29)))))))) (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.cons part_35 (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))))))))

private theorem chain_19 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 41120 0 51095 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (chain_21))

private theorem part_41 : entry 300 319 12 8 8 12 1055275 1078048 33598 48484 40802 0 3 361605 51095 1000000 = true := by
  decide +kernel

private theorem part_42 : entry 300 319 12 8 8 12 1055275 1078048 33598 40802 33686 0 3 306677 51095 1000000 = true := by
  decide +kernel

private theorem part_43 : entry 300 319 12 8 8 12 1055275 1078048 33598 33686 25878 0 4 241952 51095 1000000 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 12 8 8 12 1055275 1078048 33598 25878 13888 0 4 117141 51095 1000000 = true := by
  decide +kernel

private theorem chain_45 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 13888 51095 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 13888) < 51095)

private theorem chain_42 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 40802 51095 1000000 :=
  ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (chain_45)))

private theorem chain_17 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 48484 0 1000000 :=
  ChainAt.split (mid:=51095) (ChainAt.cons part_18 (chain_19)) (ChainAt.cons part_41 (chain_42))

private theorem chain_9 : ChainAt 300 319 12 8 8 12 1055275 1078048 33598 75603 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (chain_17))))))))

private theorem covered : Covers 300 319 12 8 8 12 1055275 1078048 33598 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 8 12 12 1055275 1078048 33598 20 = true := by
  decide +kernel

theorem closeK8H12B12N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 12 ≤ B.card) (hu : B.card ≤ 12) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 12) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
