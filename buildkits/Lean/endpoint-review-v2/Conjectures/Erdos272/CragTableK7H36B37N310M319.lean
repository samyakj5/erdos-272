module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 36 to 37. -/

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


private theorem part_0 : entry 310 319 37 7 7 36 981011 1140918 105580 254000 135199 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 37 7 7 36 981011 1140918 105580 135199 89181 0 4 738723 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 37 7 7 36 981011 1140918 105580 89181 73426 0 5 600598 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 37 7 7 36 981011 1140918 105580 73426 69517 0 5 545279 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 37 7 7 36 981011 1140918 105580 69517 0 0 6 530656 0 75167 = true := by
  decide +kernel

private theorem part_6 : entry 310 319 37 7 7 36 981011 1140918 105580 69517 0 0 6 443719 75167 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 310 319 37 7 7 36 981011 1140918 105580 69517 0 1000000 :=
  ChainAt.split (mid:=75167) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 310 319 37 7 7 36 981011 1140918 105580 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 37 36 981011 1140918 105580 10 = true := by
  decide +kernel

theorem closeK7H36B37N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 37) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
