module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 46 to 58. -/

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


private theorem part_0 : entry 300 368 58 2 4 46 900644 988102 141828 254000 168264 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 58 2 4 46 900644 988102 141828 168264 140873 0 2 823734 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 58 2 4 46 900644 988102 141828 140873 137681 0 2 753996 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 368 58 2 4 46 900644 988102 141828 137681 0 0 2 745442 0 164860 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 58 2 4 46 900644 988102 141828 137681 0 0 2 666374 164860 1000000 = true := by
  decide +kernel

private theorem chain_3 : ChainAt 300 368 58 2 4 46 900644 988102 141828 137681 0 1000000 :=
  ChainAt.split (mid:=164860) (ChainAt.endAt part_4) (ChainAt.endAt part_5)

private theorem covered : Covers 300 368 58 2 4 46 900644 988102 141828 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3)))

private theorem checked : verify 300 2 58 46 900644 988102 141828 69 = true := by
  decide +kernel

theorem closeK2H46B58N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 46 ≤ B.card) (hu : B.card ≤ 58) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
