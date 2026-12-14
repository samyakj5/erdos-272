module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 19 to 21. -/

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


private theorem part_0 : entry 340 368 21 8 8 19 1034457 1216134 52487 254000 154006 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 21 8 8 19 1034457 1216134 52487 154006 94023 0 2 788206 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 21 8 8 19 1034457 1216134 52487 94023 60543 0 3 616598 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 21 8 8 19 1034457 1216134 52487 60543 42924 0 4 495444 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 21 8 8 19 1034457 1216134 52487 42924 32814 0 4 417697 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 21 8 8 19 1034457 1216134 52487 32814 26535 0 5 365627 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 21 8 8 19 1034457 1216134 52487 26535 18647 2 5 329126 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 21 8 8 19 1034457 1216134 52487 18647 0 2 5 276443 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 21 8 8 19 1034457 1216134 52487 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.endAt part_7)))))))

private theorem checked : verify 340 8 21 19 1034457 1216134 52487 29 = true := by
  decide +kernel

theorem closeK8H19B21N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 19 ≤ B.card) (hu : B.card ≤ 21) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 19) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
