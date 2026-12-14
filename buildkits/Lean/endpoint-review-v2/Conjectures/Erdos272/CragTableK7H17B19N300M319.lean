module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 17 to 19. -/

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


private theorem part_0 : entry 300 319 19 7 7 17 1030943 1149813 54372 254000 161251 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 19 7 7 17 1030943 1149813 54372 161251 100859 0 2 806456 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 19 7 7 17 1030943 1149813 54372 100859 66305 0 3 638501 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 19 7 7 17 1030943 1149813 54372 66305 48311 0 3 518330 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 19 7 7 17 1030943 1149813 54372 48311 37861 0 4 442930 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 19 7 7 17 1030943 1149813 54372 37861 30911 0 4 392493 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 19 7 7 17 1030943 1149813 54372 30911 26904 0 4 354965 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 19 7 7 17 1030943 1149813 54372 26904 24787 0 4 331383 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 19 7 7 17 1030943 1149813 54372 24787 22232 2 4 318212 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 19 7 7 17 1030943 1149813 54372 22232 18363 2 4 301542 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 19 7 7 17 1030943 1149813 54372 18363 12760 2 4 274355 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 19 7 7 17 1030943 1149813 54372 12760 0 2 4 229255 0 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 319 19 7 7 17 1030943 1149813 54372 22232 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.endAt part_11))

private theorem covered : Covers 300 319 19 7 7 17 1030943 1149813 54372 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 7 19 17 1030943 1149813 54372 20 = true := by
  decide +kernel

theorem closeK7H17B19N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 17 ≤ B.card) (hu : B.card ≤ 19) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 17) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
