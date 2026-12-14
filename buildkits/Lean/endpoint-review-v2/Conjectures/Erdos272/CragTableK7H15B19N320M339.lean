module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 15 to 19. -/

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


private theorem part_0 : entry 320 339 19 7 7 15 1034918 1128591 51278 254000 172427 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 19 7 7 15 1034918 1128591 51278 172427 114038 0 2 833821 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 19 7 7 15 1034918 1128591 51278 114038 71306 0 2 678725 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 19 7 7 15 1034918 1128591 51278 71306 50607 0 3 537398 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 19 7 7 15 1034918 1128591 51278 50607 38626 0 3 453254 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 19 7 7 15 1034918 1128591 51278 38626 30801 0 4 396404 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 19 7 7 15 1034918 1128591 51278 30801 25465 0 4 354339 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 19 7 7 15 1034918 1128591 51278 25465 21137 0 4 322490 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 19 7 7 15 1034918 1128591 51278 21137 14653 2 4 294106 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 19 7 7 15 1034918 1128591 51278 14653 0 2 4 245434 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 320 339 19 7 7 15 1034918 1128591 51278 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (ChainAt.endAt part_9)))))))))

private theorem checked : verify 320 7 19 15 1034918 1128591 51278 20 = true := by
  decide +kernel

theorem closeK7H15B19N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 15 ≤ B.card) (hu : B.card ≤ 19) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 15) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
