module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 36 to 39. -/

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


private theorem part_0 : entry 320 339 39 7 7 36 978532 1149582 104967 254000 134427 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 39 7 7 36 978532 1149582 104967 134427 92715 0 4 736620 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 39 7 7 36 978532 1149582 104967 92715 76130 0 5 612317 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 39 7 7 36 978532 1149582 104967 76130 71969 0 5 555168 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 39 7 7 36 978532 1149582 104967 71969 68958 0 5 539875 0 78063 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 39 7 7 36 978532 1149582 104967 68958 0 0 5 528532 0 78063 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 39 7 7 36 978532 1149582 104967 71969 0 0 6 452671 78063 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 320 339 39 7 7 36 978532 1149582 104967 71969 0 1000000 :=
  ChainAt.split (mid:=78063) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.endAt part_7)

private theorem covered : Covers 320 339 39 7 7 36 978532 1149582 104967 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 7 39 36 978532 1149582 104967 20 = true := by
  decide +kernel

theorem closeK7H36B39N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
