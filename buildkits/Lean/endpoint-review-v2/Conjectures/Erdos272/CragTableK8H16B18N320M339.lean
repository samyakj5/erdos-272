module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 16 to 18. -/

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


private theorem part_0 : entry 320 339 18 8 8 16 1040098 1162406 48502 254000 177371 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 18 8 8 16 1040098 1162406 48502 177371 124742 0 2 845643 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 18 8 8 16 1040098 1162406 48502 124742 88813 0 2 709711 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 18 8 8 16 1040098 1162406 48502 88813 65986 0 3 599365 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 18 8 8 16 1040098 1162406 48502 65986 52913 0 3 517089 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 18 8 8 16 1040098 1162406 48502 52913 44572 0 4 463391 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 18 8 8 16 1040098 1162406 48502 44572 38302 0 4 425576 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 18 8 8 16 1040098 1162406 48502 38302 34158 0 4 394752 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 18 8 8 16 1040098 1162406 48502 34158 31633 0 4 372972 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 18 8 8 16 1040098 1162406 48502 31633 29249 0 4 359048 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 18 8 8 16 1040098 1162406 48502 29249 26311 2 4 345381 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 18 8 8 16 1040098 1162406 48502 26311 22469 2 4 327748 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 18 8 8 16 1040098 1162406 48502 22469 17040 2 5 303128 0 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 18 8 8 16 1040098 1162406 48502 17040 9556 2 5 264409 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 18 8 8 16 1040098 1162406 48502 9556 0 2 5 198844 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 18 8 8 16 1040098 1162406 48502 31633 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.endAt part_14)))))

private theorem covered : Covers 320 339 18 8 8 16 1040098 1162406 48502 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 320 8 18 16 1040098 1162406 48502 20 = true := by
  decide +kernel

theorem closeK8H16B18N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 16 ≤ B.card) (hu : B.card ≤ 18) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 16) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
