module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 304 through 309, with avoiders of sizes 7 to 7 and 44 to 45. -/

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


private theorem part_0 : entry 304 309 45 7 7 44 956597 1101154 131083 254000 148693 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 304 309 45 7 7 44 956597 1101154 131083 148693 109894 0 4 774549 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 304 309 45 7 7 44 956597 1101154 131083 109894 97981 0 5 666340 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 304 309 45 7 7 44 956597 1101154 131083 97981 95374 0 6 629373 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 304 309 45 7 7 44 956597 1101154 131083 95374 89806 0 5 620988 0 106775 = true := by
  decide +kernel

private theorem part_7 : entry 304 309 45 7 7 44 956597 1101154 131083 89806 0 0 7 602687 0 53387 = true := by
  decide +kernel

private theorem part_8 : entry 304 309 45 7 7 44 956597 1101154 131083 89806 88314 0 5 561994 53387 106775 = true := by
  decide +kernel

private theorem part_10 : entry 304 309 45 7 7 44 956597 1101154 131083 88314 0 0 7 556053 53387 80081 = true := by
  decide +kernel

private theorem part_12 : entry 304 309 45 7 7 44 956597 1101154 131083 88314 0 0 7 530078 80081 93428 = true := by
  decide +kernel

private theorem part_14 : entry 304 309 45 7 7 44 956597 1101154 131083 88314 0 0 6 515246 93428 100101 = true := by
  decide +kernel

private theorem part_15 : entry 304 309 45 7 7 44 956597 1101154 131083 88314 0 0 7 507260 100101 106775 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 88314 93428 106775 :=
  ChainAt.split (mid:=100101) (ChainAt.endAt part_14) (ChainAt.endAt part_15)

private theorem chain_11 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 88314 80081 106775 :=
  ChainAt.split (mid:=93428) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 88314 53387 106775 :=
  ChainAt.split (mid:=80081) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 89806 0 106775 :=
  ChainAt.split (mid:=53387) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_16 : entry 304 309 45 7 7 44 956597 1101154 131083 95374 91092 0 6 533603 106775 1000000 = true := by
  decide +kernel

private theorem part_18 : entry 304 309 45 7 7 44 956597 1101154 131083 91092 88839 0 7 512874 106775 154755 = true := by
  decide +kernel

private theorem part_21 : entry 304 309 45 7 7 44 956597 1101154 131083 88839 0 0 7 501526 106775 118770 = true := by
  decide +kernel

private theorem part_22 : entry 304 309 45 7 7 44 956597 1101154 131083 88839 0 0 7 485316 118770 130765 = true := by
  decide +kernel

private theorem chain_20 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 88839 106775 130765 :=
  ChainAt.split (mid:=118770) (ChainAt.endAt part_21) (ChainAt.endAt part_22)

private theorem part_23 : entry 304 309 45 7 7 44 956597 1101154 131083 88839 0 0 7 467154 130765 154755 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 88839 106775 154755 :=
  ChainAt.split (mid:=130765) (chain_20) (ChainAt.endAt part_23)

private theorem part_24 : entry 304 309 45 7 7 44 956597 1101154 131083 91092 0 0 7 438816 154755 1000000 = true := by
  decide +kernel

private theorem chain_17 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 91092 106775 1000000 :=
  ChainAt.split (mid:=154755) (ChainAt.cons part_18 (chain_19)) (ChainAt.endAt part_24)

private theorem chain_4 : ChainAt 304 309 45 7 7 44 956597 1101154 131083 95374 0 1000000 :=
  ChainAt.split (mid:=106775) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_16 (chain_17))

private theorem covered : Covers 304 309 45 7 7 44 956597 1101154 131083 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 304 7 45 44 956597 1101154 131083 6 = true := by
  decide +kernel

theorem closeK7H44B45N304M309 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 304 ≤ n) (hm : n ≤ 309) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 44 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 304) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
