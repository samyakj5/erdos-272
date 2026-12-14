module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 40 to 42. -/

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


private theorem part_0 : entry 320 339 42 7 7 40 970409 1159289 112720 254000 137160 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 42 7 7 40 970409 1159289 112720 137160 97012 0 4 744037 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 42 7 7 40 970409 1159289 112720 97012 83250 0 5 626269 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 42 7 7 40 970409 1159289 112720 83250 79934 0 5 580396 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 42 7 7 40 970409 1159289 112720 79934 0 0 5 568787 0 87610 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 42 7 7 40 970409 1159289 112720 79934 0 0 6 481062 87610 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 320 339 42 7 7 40 970409 1159289 112720 79934 0 1000000 :=
  ChainAt.split (mid:=87610) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 320 339 42 7 7 40 970409 1159289 112720 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 7 42 40 970409 1159289 112720 20 = true := by
  decide +kernel

theorem closeK7H40B42N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 40 ≤ B.card) (hu : B.card ≤ 42) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 40) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
