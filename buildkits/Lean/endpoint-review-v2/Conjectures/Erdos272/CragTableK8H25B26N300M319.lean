module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 25 to 26. -/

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


private theorem part_0 : entry 300 319 26 8 8 25 1011931 1188869 74665 254000 153866 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 26 8 8 25 1011931 1188869 74665 153866 103105 0 3 787850 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 26 8 8 25 1011931 1188869 74665 103105 76973 0 4 645534 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 26 8 8 25 1011931 1188869 74665 76973 65387 0 5 558215 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 26 8 8 25 1011931 1188869 74665 65387 59031 0 5 514752 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 26 8 8 25 1011931 1188869 74665 59031 56152 0 5 489260 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 26 8 8 25 1011931 1188869 74665 56152 51484 2 5 477263 0 59719 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 26 8 8 25 1011931 1188869 74665 51484 47858 2 5 457136 0 59719 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 26 8 8 25 1011931 1188869 74665 47858 45213 2 5 440864 0 59719 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 26 8 8 25 1011931 1188869 74665 45213 43185 2 5 428601 0 59719 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 26 8 8 25 1011931 1188869 74665 43185 41597 2 5 418955 0 59719 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 26 8 8 25 1011931 1188869 74665 41597 40261 2 5 411241 0 59719 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 26 8 8 25 1011931 1188869 74665 40261 31657 2 6 404637 0 29859 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 26 8 8 25 1011931 1188869 74665 31657 25579 2 6 359183 0 29859 = true := by
  decide +kernel

private theorem part_16 : entry 300 319 26 8 8 25 1011931 1188869 74665 25579 0 2 6 323203 0 29859 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 26 8 8 25 1011931 1188869 74665 40261 36157 2 6 352908 29859 59719 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 26 8 8 25 1011931 1188869 74665 36157 32921 2 6 326113 29859 59719 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 26 8 8 25 1011931 1188869 74665 32921 30325 2 6 303115 29859 59719 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 26 8 8 25 1011931 1188869 74665 30325 28359 2 6 283141 29859 59719 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 26 8 8 25 1011931 1188869 74665 28359 26657 2 6 266880 29859 59719 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 26 8 8 25 1011931 1188869 74665 26657 0 2 6 251829 29859 59719 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 319 26 8 8 25 1011931 1188869 74665 40261 0 59719 :=
  ChainAt.split (mid:=29859) (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.endAt part_16))) (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.endAt part_22))))))

private theorem chain_9 : ChainAt 300 319 26 8 8 25 1011931 1188869 74665 47858 0 59719 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (chain_13))))

private theorem part_23 : entry 300 319 26 8 8 25 1011931 1188869 74665 56152 52037 0 6 392805 59719 1000000 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 26 8 8 25 1011931 1188869 74665 52037 49946 0 6 366824 59719 1000000 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 26 8 8 25 1011931 1188869 74665 49946 44579 2 6 352730 59719 82586 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 26 8 8 25 1011931 1188869 74665 44579 40087 2 6 312942 59719 82586 = true := by
  decide +kernel

private theorem part_28 : entry 300 319 26 8 8 25 1011931 1188869 74665 40087 36318 2 6 273948 59719 82586 = true := by
  decide +kernel

private theorem part_29 : entry 300 319 26 8 8 25 1011931 1188869 74665 36318 31807 2 6 234519 59719 82586 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 26 8 8 25 1011931 1188869 74665 31807 0 2 7 169620 59719 82586 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 26 8 8 25 1011931 1188869 74665 49946 43058 2 6 289470 82586 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 26 8 8 25 1011931 1188869 74665 43058 33641 2 6 203736 82586 1000000 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 300 319 26 8 8 25 1011931 1188869 74665 33641 82586 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33641) < 82586)

private theorem chain_25 : ChainAt 300 319 26 8 8 25 1011931 1188869 74665 49946 59719 1000000 :=
  ChainAt.split (mid:=82586) (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.cons part_29 (ChainAt.endAt part_30))))) (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))

private theorem chain_6 : ChainAt 300 319 26 8 8 25 1011931 1188869 74665 56152 0 1000000 :=
  ChainAt.split (mid:=59719) (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9))) (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25)))

private theorem covered : Covers 300 319 26 8 8 25 1011931 1188869 74665 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 300 8 26 25 1011931 1188869 74665 20 = true := by
  decide +kernel

theorem closeK8H25B26N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 25 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 25) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
