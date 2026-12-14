module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 14 to 15. -/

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


private theorem part_0 : entry 320 339 15 8 8 14 1048915 1135976 40123 254000 190158 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 15 8 8 14 1048915 1135976 40123 190158 145741 0 2 875477 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 15 8 8 14 1048915 1135976 40123 145741 111583 0 2 766855 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 15 8 8 14 1048915 1135976 40123 111583 80742 0 2 671415 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 15 8 8 14 1048915 1135976 40123 80742 61458 0 3 571637 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 15 8 8 14 1048915 1135976 40123 61458 48660 0 3 499149 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 15 8 8 14 1048915 1135976 40123 48660 40375 0 3 444515 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 15 8 8 14 1048915 1135976 40123 40375 33653 0 4 405205 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 15 8 8 14 1048915 1135976 40123 33653 27427 0 4 370230 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 15 8 8 14 1048915 1135976 40123 27427 22884 0 4 334556 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 15 8 8 14 1048915 1135976 40123 22884 16944 2 4 305884 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 15 8 8 14 1048915 1135976 40123 16944 8743 2 4 263673 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 15 8 8 14 1048915 1135976 40123 8743 0 2 4 190343 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 15 8 8 14 1048915 1135976 40123 27427 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.endAt part_12)))

private theorem covered : Covers 320 339 15 8 8 14 1048915 1135976 40123 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 320 8 15 14 1048915 1135976 40123 20 = true := by
  decide +kernel

theorem closeK8H14B15N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 14 ≤ B.card) (hu : B.card ≤ 15) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 14) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
