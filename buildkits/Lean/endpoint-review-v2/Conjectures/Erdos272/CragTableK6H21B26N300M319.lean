module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 21 to 26. -/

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


private theorem part_0 : entry 300 319 26 6 6 21 1006983 1152437 74665 254000 138280 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 26 6 6 21 1006983 1152437 74665 138280 79304 0 2 747055 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 26 6 6 21 1006983 1152437 74665 79304 55701 0 3 566554 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 26 6 6 21 1006983 1152437 74665 55701 46047 0 4 475356 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 26 6 6 21 1006983 1152437 74665 46047 41961 0 4 432506 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 26 6 6 21 1006983 1152437 74665 41961 0 0 4 413022 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 319 26 6 6 21 1006983 1152437 74665 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.endAt part_5)))))

private theorem checked : verify 300 6 26 21 1006983 1152437 74665 20 = true := by
  decide +kernel

theorem closeK6H21B26N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 21 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 21) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
