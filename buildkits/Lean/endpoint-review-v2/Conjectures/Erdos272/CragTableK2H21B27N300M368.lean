module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 368, with avoiders of sizes 2 to 4 and 21 to 27. -/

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


private theorem part_0 : entry 300 368 27 2 4 21 988921 1136797 67661 254000 144292 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 368 27 2 4 21 988921 1136797 67661 144292 79344 0 2 763050 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 368 27 2 4 21 988921 1136797 67661 79344 0 0 2 566696 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 368 27 2 4 21 988921 1136797 67661 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.endAt part_2))

private theorem checked : verify 300 2 27 21 988921 1136797 67661 69 = true := by
  decide +kernel

theorem closeK2H21B27N300M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 368) (hk : 2 ≤ Y.card)
    (hy : Y.card ≤ 4) (hb : 21 ≤ B.card) (hu : B.card ≤ 27) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 2) hk hy
    (by decide : 4 < 21) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
