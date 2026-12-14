module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 12 to 13. -/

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


private theorem part_0 : entry 320 339 13 8 8 12 1054776 1091586 34493 254000 211138 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 13 8 8 12 1054776 1091586 34493 211138 174105 0 2 922330 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 13 8 8 12 1054776 1091586 34493 174105 146057 0 2 837852 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 13 8 8 12 1054776 1091586 34493 146057 123265 0 2 767683 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 13 8 8 12 1054776 1091586 34493 123265 98509 0 2 705517 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 13 8 8 12 1054776 1091586 34493 98509 77736 0 2 631057 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 13 8 8 12 1054776 1091586 34493 77736 65074 0 2 560958 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 13 8 8 12 1054776 1091586 34493 65074 56192 0 3 513527 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 13 8 8 12 1054776 1091586 34493 56192 49223 0 3 477432 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 13 8 8 12 1054776 1091586 34493 49223 43348 0 3 447060 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 13 8 8 12 1054776 1091586 34493 43348 39222 0 3 419738 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 13 8 8 12 1054776 1091586 34493 39222 35430 0 3 399425 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 13 8 8 12 1054776 1091586 34493 35430 32852 0 3 379792 0 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 13 8 8 12 1054776 1091586 34493 32852 30200 0 3 365837 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 13 8 8 12 1054776 1091586 34493 30200 28312 0 3 350897 0 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 13 8 8 12 1054776 1091586 34493 28312 26935 0 3 339858 0 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 13 8 8 12 1054776 1091586 34493 26935 20473 2 4 331572 0 27703 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 13 8 8 12 1054776 1091586 34493 20473 13565 2 4 289502 0 27703 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 13 8 8 12 1054776 1091586 34493 13565 6580 2 4 236272 0 27703 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 13 8 8 12 1054776 1091586 34493 6580 0 2 4 165569 0 27703 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 320 339 13 8 8 12 1054776 1091586 34493 13565 0 27703 :=
  ChainAt.cons part_19 (ChainAt.endAt part_20)

private theorem part_21 : entry 320 339 13 8 8 12 1054776 1091586 34493 26935 20723 0 4 261475 27703 1000000 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 13 8 8 12 1054776 1091586 34493 20723 11827 2 4 199125 27703 1000000 = true := by
  decide +kernel

private theorem chain_23 : ChainAt 320 339 13 8 8 12 1054776 1091586 34493 11827 27703 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 11827) < 27703)

private theorem chain_16 : ChainAt 320 339 13 8 8 12 1054776 1091586 34493 26935 0 1000000 :=
  ChainAt.split (mid:=27703) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))) (ChainAt.cons part_21 (ChainAt.cons part_22 (chain_23)))

private theorem chain_9 : ChainAt 320 339 13 8 8 12 1054776 1091586 34493 49223 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))))))

private theorem covered : Covers 320 339 13 8 8 12 1054776 1091586 34493 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 320 8 13 12 1054776 1091586 34493 20 = true := by
  decide +kernel

theorem closeK8H12B13N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 12 ≤ B.card) (hu : B.card ≤ 13) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 12) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
