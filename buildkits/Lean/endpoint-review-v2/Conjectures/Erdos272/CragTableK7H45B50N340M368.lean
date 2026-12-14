module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 45 to 50. -/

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


private theorem part_0 : entry 340 368 50 7 7 45 956512 1144881 123368 254000 144334 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 50 7 7 45 956512 1144881 123368 144334 106450 0 4 763161 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 50 7 7 45 956512 1144881 123368 106450 94581 0 5 655868 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 50 7 7 45 956512 1144881 123368 94581 91967 0 5 618415 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 50 7 7 45 956512 1144881 123368 91967 89272 0 5 609856 0 102467 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 50 7 7 45 956512 1144881 123368 89272 0 0 5 600903 0 102467 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 50 7 7 45 956512 1144881 123368 91967 0 0 6 522255 102467 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 340 368 50 7 7 45 956512 1144881 123368 91967 0 1000000 :=
  ChainAt.split (mid:=102467) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.endAt part_7)

private theorem covered : Covers 340 368 50 7 7 45 956512 1144881 123368 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 7 50 45 956512 1144881 123368 29 = true := by
  decide +kernel

theorem closeK7H45B50N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 45 ≤ B.card) (hu : B.card ≤ 50) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 45) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
