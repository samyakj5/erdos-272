module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 13 to 17. -/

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


private theorem part_0 : entry 300 319 17 6 6 13 1034599 1063420 48486 254000 184669 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 17 6 6 13 1034599 1063420 48486 184669 128729 0 2 862797 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 17 6 6 13 1034599 1063420 48486 128729 89163 0 2 720911 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 17 6 6 13 1034599 1063420 48486 89163 52741 0 2 600538 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 17 6 6 13 1034599 1063420 48486 52741 35978 0 2 462643 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 17 6 6 13 1034599 1063420 48486 35978 25316 0 3 382692 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 17 6 6 13 1034599 1063420 48486 25316 17866 0 3 321555 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 17 6 6 13 1034599 1063420 48486 17866 13242 0 3 270662 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 17 6 6 13 1034599 1063420 48486 13242 0 2 3 233482 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 319 17 6 6 13 1034599 1063420 48486 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.endAt part_8))))))))

private theorem checked : verify 300 6 17 13 1034599 1063420 48486 20 = true := by
  decide +kernel

theorem closeK6H13B17N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 13 ≤ B.card) (hu : B.card ≤ 17) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 13) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
