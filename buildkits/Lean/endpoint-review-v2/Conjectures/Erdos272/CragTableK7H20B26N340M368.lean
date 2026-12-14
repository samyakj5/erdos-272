module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 7 to 7 and 20 to 26. -/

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


private theorem part_0 : entry 340 368 26 7 7 20 1018741 1193575 65150 254000 145882 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 26 7 7 20 1018741 1193575 65150 145882 84760 0 2 767225 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 26 7 7 20 1018741 1193575 65150 84760 55669 0 3 585606 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 26 7 7 20 1018741 1193575 65150 55669 43164 0 4 475220 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 26 7 7 20 1018741 1193575 65150 43164 36205 0 4 418853 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 26 7 7 20 1018741 1193575 65150 36205 32899 0 4 383887 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 26 7 7 20 1018741 1193575 65150 32899 0 0 4 366096 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 340 368 26 7 7 20 1018741 1193575 65150 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.endAt part_6))))))

private theorem checked : verify 340 7 26 20 1018741 1193575 65150 29 = true := by
  decide +kernel

theorem closeK7H20B26N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 20 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 20) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
