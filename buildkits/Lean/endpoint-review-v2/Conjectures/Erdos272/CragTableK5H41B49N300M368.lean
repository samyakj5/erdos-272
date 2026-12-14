module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 41 to 49. -/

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


private theorem part_0 : entry 300 368 49 5 5 41 937710 1055469 121027 254000 148813 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 49 5 5 41 937710 1055469 121027 148813 115845 0 2 774860 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 49 5 5 41 937710 1055469 121027 115845 107341 0 3 684055 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 49 5 5 41 937710 1055469 121027 107341 105400 0 3 658593 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 368 49 5 5 41 937710 1055469 121027 105400 0 0 3 652642 0 119737 = true := by
  decide +kernel

private theorem part_6 : entry 300 368 49 5 5 41 937710 1055469 121027 105400 0 0 3 566313 119737 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 300 368 49 5 5 41 937710 1055469 121027 105400 0 1000000 :=
  ChainAt.split (mid:=119737) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 300 368 49 5 5 41 937710 1055469 121027 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 5 49 41 937710 1055469 121027 69 = true := by
  decide +kernel

theorem closeK5H41B49N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 41 ≤ B.card) (hu : B.card ≤ 49) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
