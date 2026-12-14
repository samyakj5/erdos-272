module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 13 to 14. -/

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


private theorem part_0 : entry 300 319 14 8 8 13 1048950 1091632 39582 254000 210518 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 14 8 8 13 1048950 1091632 39582 210518 175810 0 2 920979 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 14 8 8 13 1048950 1091632 39582 175810 149160 0 2 841929 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 14 8 8 13 1048950 1091632 39582 149160 129011 0 2 775759 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 14 8 8 13 1048950 1091632 39582 129011 115142 0 2 721697 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 14 8 8 13 1048950 1091632 39582 115142 95225 0 2 681986 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 14 8 8 13 1048950 1091632 39582 95225 81565 0 2 620505 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 14 8 8 13 1048950 1091632 39582 81565 73248 0 3 574526 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 14 8 8 13 1048950 1091632 39582 73248 66381 0 3 544622 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 14 8 8 13 1048950 1091632 39582 66381 61019 0 3 518625 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 14 8 8 13 1048950 1091632 39582 61019 56897 0 3 497375 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 14 8 8 13 1048950 1091632 39582 56897 54387 0 3 480396 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 14 8 8 13 1048950 1091632 39582 54387 52698 0 3 469755 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 14 8 8 13 1048950 1091632 39582 52698 45274 0 3 462455 0 55813 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 14 8 8 13 1048950 1091632 39582 45274 41716 0 3 428888 0 55813 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 14 8 8 13 1048950 1091632 39582 41716 40103 0 3 411824 0 55813 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 14 8 8 13 1048950 1091632 39582 40103 34845 0 4 403849 0 27906 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 14 8 8 13 1048950 1091632 39582 34845 31569 0 4 376671 0 27906 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 14 8 8 13 1048950 1091632 39582 31569 28462 2 4 358688 0 27906 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 14 8 8 13 1048950 1091632 39582 28462 25343 2 4 340748 0 27906 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 14 8 8 13 1048950 1091632 39582 25343 22395 2 4 321724 0 27906 = true := by
  decide +kernel

private theorem part_23 : entry 300 319 14 8 8 13 1048950 1091632 39582 22395 19452 2 4 302634 0 27906 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 14 8 8 13 1048950 1091632 39582 19452 16707 2 4 282275 0 27906 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 14 8 8 13 1048950 1091632 39582 16707 14046 2 4 261846 0 27906 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 14 8 8 13 1048950 1091632 39582 14046 11554 2 4 240366 0 27906 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 14 8 8 13 1048950 1091632 39582 11554 8165 2 4 218314 0 27906 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 14 8 8 13 1048950 1091632 39582 8165 3267 2 4 184055 0 27906 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 14 8 8 13 1048950 1091632 39582 3267 0 2 4 117650 0 27906 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 34845 0 27906 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.endAt part_29))))))))))

private theorem part_30 : entry 300 319 14 8 8 13 1048950 1091632 39582 40103 35633 0 4 355861 27906 55813 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 14 8 8 13 1048950 1091632 39582 35633 32536 0 4 327042 27906 55813 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 14 8 8 13 1048950 1091632 39582 32536 30198 0 4 305304 27906 55813 = true := by
  decide +kernel

private theorem part_33 : entry 300 319 14 8 8 13 1048950 1091632 39582 30198 28589 0 4 287675 27906 55813 = true := by
  decide +kernel

private theorem part_34 : entry 300 319 14 8 8 13 1048950 1091632 39582 28589 27337 0 4 274803 27906 55813 = true := by
  decide +kernel

private theorem part_36 : entry 300 319 14 8 8 13 1048950 1091632 39582 27337 23278 2 4 264296 27906 41859 = true := by
  decide +kernel

private theorem part_37 : entry 300 319 14 8 8 13 1048950 1091632 39582 23278 18955 2 4 226378 27906 41859 = true := by
  decide +kernel

private theorem part_38 : entry 300 319 14 8 8 13 1048950 1091632 39582 18955 13263 2 4 175417 27906 41859 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 13263 27906 41859 :=
  ChainAt.close (by decide +kernel : min 41859 (Maple.exteriorCost 13263) < 27906)

private theorem part_40 : entry 300 319 14 8 8 13 1048950 1091632 39582 27337 21678 0 4 210669 41859 55813 = true := by
  decide +kernel

private theorem part_41 : entry 300 319 14 8 8 13 1048950 1091632 39582 21678 11659 2 4 114086 41859 55813 = true := by
  decide +kernel

private theorem chain_42 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 11659 41859 55813 :=
  ChainAt.close (by decide +kernel : min 55813 (Maple.exteriorCost 11659) < 41859)

private theorem chain_35 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 27337 27906 55813 :=
  ChainAt.split (mid:=41859) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39)))) (ChainAt.cons part_40 (ChainAt.cons part_41 (chain_42)))

private theorem chain_31 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 35633 27906 55813 :=
  ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))))

private theorem chain_17 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 40103 0 55813 :=
  ChainAt.split (mid:=27906) (ChainAt.cons part_18 (chain_19)) (ChainAt.cons part_30 (chain_31))

private theorem part_43 : entry 300 319 14 8 8 13 1048950 1091632 39582 52698 45347 0 3 378962 55813 1000000 = true := by
  decide +kernel

private theorem part_44 : entry 300 319 14 8 8 13 1048950 1091632 39582 45347 39369 0 4 329105 55813 1000000 = true := by
  decide +kernel

private theorem part_45 : entry 300 319 14 8 8 13 1048950 1091632 39582 39369 32958 0 4 280428 55813 1000000 = true := by
  decide +kernel

private theorem part_46 : entry 300 319 14 8 8 13 1048950 1091632 39582 32958 24560 0 4 211860 55813 1000000 = true := by
  decide +kernel

private theorem chain_47 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 24560 55813 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24560) < 55813)

private theorem chain_13 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 52698 0 1000000 :=
  ChainAt.split (mid:=55813) (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (chain_17)))) (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.cons part_46 (chain_47)))))

private theorem chain_9 : ChainAt 300 319 14 8 8 13 1048950 1091632 39582 66381 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (chain_13))))

private theorem covered : Covers 300 319 14 8 8 13 1048950 1091632 39582 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 8 14 13 1048950 1091632 39582 20 = true := by
  decide +kernel

theorem closeK8H13B14N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 13 ≤ B.card) (hu : B.card ≤ 14) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 13) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
