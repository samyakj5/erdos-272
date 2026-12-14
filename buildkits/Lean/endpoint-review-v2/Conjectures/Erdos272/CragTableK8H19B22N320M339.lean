module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 19 to 22. -/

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


private theorem part_0 : entry 320 339 22 8 8 19 1028471 1189635 59553 254000 162551 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 22 8 8 19 1028471 1189635 59553 162551 108439 0 2 809687 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 22 8 8 19 1028471 1189635 59553 108439 76261 0 3 661936 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 22 8 8 19 1028471 1189635 59553 76261 60390 0 4 555642 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 22 8 8 19 1028471 1189635 59553 60390 50525 0 4 494822 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 22 8 8 19 1028471 1189635 59553 50525 45254 0 4 452890 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 22 8 8 19 1028471 1189635 59553 45254 41662 0 4 428794 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 22 8 8 19 1028471 1189635 59553 41662 39936 0 4 411560 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 22 8 8 19 1028471 1189635 59553 39936 30737 2 5 403014 0 41673 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 22 8 8 19 1028471 1189635 59553 30737 23350 2 5 353974 0 41673 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 22 8 8 19 1028471 1189635 59553 23350 17271 2 5 308949 0 41673 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 22 8 8 19 1028471 1189635 59553 17271 11260 2 5 266173 0 41673 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 22 8 8 19 1028471 1189635 59553 11260 0 2 5 215561 0 41673 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 22 8 8 19 1028471 1189635 59553 39936 0 41673 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.endAt part_13))))

private theorem part_14 : entry 320 339 22 8 8 19 1028471 1189635 59553 39936 35422 0 5 324533 41673 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 22 8 8 19 1028471 1189635 59553 35422 28705 2 5 290117 41673 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 22 8 8 19 1028471 1189635 59553 28705 19553 2 5 227245 41673 1000000 = true := by
  decide +kernel

private theorem chain_17 : ChainAt 320 339 22 8 8 19 1028471 1189635 59553 19553 41673 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19553) < 41673)

private theorem chain_14 : ChainAt 320 339 22 8 8 19 1028471 1189635 59553 39936 41673 1000000 :=
  ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (chain_17)))

private theorem chain_8 : ChainAt 320 339 22 8 8 19 1028471 1189635 59553 39936 0 1000000 :=
  ChainAt.split (mid:=41673) (chain_9) (chain_14)

private theorem covered : Covers 320 339 22 8 8 19 1028471 1189635 59553 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (chain_8))))))))

private theorem checked : verify 320 8 22 19 1028471 1189635 59553 20 = true := by
  decide +kernel

theorem closeK8H19B22N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 19 ≤ B.card) (hu : B.card ≤ 22) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 19) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
