module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 5 to 5 and 26 to 34. -/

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


private theorem part_0 : entry 300 368 34 5 5 26 980425 1122636 85029 254000 141797 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 34 5 5 26 980425 1122636 85029 141797 87393 0 2 756453 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 34 5 5 26 980425 1122636 85029 87393 69964 0 2 594581 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 368 34 5 5 26 980425 1122636 85029 69964 0 0 3 532349 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 34 5 5 26 980425 1122636 85029 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.endAt part_3)))

private theorem checked : verify 300 5 34 26 980425 1122636 85029 69 = true := by
  decide +kernel

theorem closeK5H26B34N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 5 ≤ Y.card)
    (hy : Y.card ≤ 5) (hb : 26 ≤ B.card) (hu : B.card ≤ 34) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 5) hk hy
    (by decide : 5 < 26) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
