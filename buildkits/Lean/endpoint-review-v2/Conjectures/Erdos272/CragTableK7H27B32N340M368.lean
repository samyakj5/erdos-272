module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 27 to 32. -/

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


private theorem part_0 : entry 340 368 32 7 7 27 1002719 1223964 80103 254000 129894 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 32 7 7 27 1002719 1223964 80103 129894 80575 0 3 724151 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 32 7 7 27 1002719 1223964 80103 80575 57953 0 4 571049 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 32 7 7 27 1002719 1223964 80103 57953 49027 0 5 484803 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 32 7 7 27 1002719 1223964 80103 49027 0 0 5 446175 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 32 7 7 27 1002719 1223964 80103 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.endAt part_4))))

private theorem checked : verify 340 7 32 27 1002719 1223964 80103 29 = true := by
  decide +kernel

theorem closeK7H27B32N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 27 ≤ B.card) (hu : B.card ≤ 32) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
