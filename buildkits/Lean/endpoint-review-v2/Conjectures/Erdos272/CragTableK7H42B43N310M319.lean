module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 42 to 43. -/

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


private theorem part_0 : entry 310 319 43 7 7 42 964292 1131313 121942 254000 142605 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 43 7 7 42 964292 1131313 121942 142605 102747 0 4 758596 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 43 7 7 42 964292 1131313 121942 102747 89549 0 5 644418 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 43 7 7 42 964292 1131313 121942 89549 86375 0 5 601829 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 43 7 7 42 964292 1131313 121942 86375 81449 0 5 591127 0 95494 = true := by
  decide +kernel

private theorem part_6 : entry 310 319 43 7 7 42 964292 1131313 121942 81449 0 0 5 574120 0 95494 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 43 7 7 42 964292 1131313 121942 86375 82390 0 6 503342 95494 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 43 7 7 42 964292 1131313 121942 82390 0 0 6 483135 95494 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 310 319 43 7 7 42 964292 1131313 121942 86375 0 1000000 :=
  ChainAt.split (mid:=95494) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (ChainAt.endAt part_8))

private theorem covered : Covers 310 319 43 7 7 42 964292 1131313 121942 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 43 42 964292 1131313 121942 10 = true := by
  decide +kernel

theorem closeK7H42B43N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 42 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 42) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
