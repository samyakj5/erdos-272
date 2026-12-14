module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 27 to 27. -/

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


private theorem part_0 : entry 300 319 27 7 7 27 1006528 1189513 77524 254000 133412 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 27 7 7 27 1006528 1189513 77524 133412 81292 0 3 733847 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 27 7 7 27 1006528 1189513 77524 81292 56517 0 4 573570 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 27 7 7 27 1006528 1189513 77524 56517 48483 0 5 478801 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 27 7 7 27 1006528 1189513 77524 48483 45692 0 5 443712 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 27 7 7 27 1006528 1189513 77524 45692 0 0 5 430848 0 47996 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 27 7 7 27 1006528 1189513 77524 45692 0 0 5 349793 47996 1000000 = true := by
  decide +kernel

private theorem chain_5 : ChainAt 300 319 27 7 7 27 1006528 1189513 77524 45692 0 1000000 :=
  ChainAt.split (mid:=47996) (ChainAt.endAt part_6) (ChainAt.endAt part_7)

private theorem covered : Covers 300 319 27 7 7 27 1006528 1189513 77524 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 7 27 27 1006528 1189513 77524 20 = true := by
  decide +kernel

theorem closeK7H27B27N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 27 ≤ B.card) (hu : B.card ≤ 27) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
