module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 50 to 58. -/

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


private theorem part_0 : entry 300 368 58 5 5 50 913273 1006247 141828 254000 161044 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 58 5 5 50 913273 1006247 141828 161044 136074 0 2 805940 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 58 5 5 50 913273 1006247 141828 136074 133284 0 3 741099 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 58 5 5 50 913273 1006247 141828 133284 128967 0 3 733496 0 158363 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 58 5 5 50 913273 1006247 141828 128967 0 0 3 721574 0 79181 = true := by
  decide +kernel

private theorem part_7 : entry 300 368 58 5 5 50 913273 1006247 141828 128967 126294 0 3 685654 79181 158363 = true := by
  decide +kernel

private theorem part_9 : entry 300 368 58 5 5 50 913273 1006247 141828 126294 0 0 3 676724 79181 118772 = true := by
  decide +kernel

private theorem part_10 : entry 300 368 58 5 5 50 913273 1006247 141828 126294 0 0 3 652897 118772 158363 = true := by
  decide +kernel

private theorem chain_8 : ChainAt 300 368 58 5 5 50 913273 1006247 141828 126294 79181 158363 :=
  ChainAt.split (mid:=118772) (ChainAt.endAt part_9) (ChainAt.endAt part_10)

private theorem chain_5 : ChainAt 300 368 58 5 5 50 913273 1006247 141828 128967 0 158363 :=
  ChainAt.split (mid:=79181) (ChainAt.endAt part_6) (ChainAt.cons part_7 (chain_8))

private theorem part_11 : entry 300 368 58 5 5 50 913273 1006247 141828 133284 126021 0 3 653113 158363 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 368 58 5 5 50 913273 1006247 141828 126021 0 0 3 622606 158363 1000000 = true := by
  decide +kernel

private theorem chain_3 : ChainAt 300 368 58 5 5 50 913273 1006247 141828 133284 0 1000000 :=
  ChainAt.split (mid:=158363) (ChainAt.cons part_4 (chain_5)) (ChainAt.cons part_11 (ChainAt.endAt part_12))

private theorem covered : Covers 300 368 58 5 5 50 913273 1006247 141828 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3)))

private theorem checked : verify 300 5 58 50 913273 1006247 141828 69 = true := by
  decide +kernel

theorem closeK5H50B58N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 50 ≤ B.card) (hu : B.card ≤ 58) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 50) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
