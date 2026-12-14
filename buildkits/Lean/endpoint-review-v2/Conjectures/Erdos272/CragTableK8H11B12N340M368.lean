module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 11 to 12. -/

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


private theorem part_0 : entry 340 368 12 8 8 11 1059435 1078264 29226 254000 227226 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 12 8 8 11 1059435 1078264 29226 227226 199723 0 2 956699 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 12 8 8 11 1059435 1078264 29226 199723 178986 0 2 897142 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 12 8 8 11 1059435 1078264 29226 178986 159820 0 2 849469 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 12 8 8 11 1059435 1078264 29226 159820 143729 0 2 802884 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 12 8 8 11 1059435 1078264 29226 143729 129096 0 2 761567 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 12 8 8 11 1059435 1078264 29226 129096 117675 0 2 721933 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 12 8 8 11 1059435 1078264 29226 117675 95232 0 2 689410 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 12 8 8 11 1059435 1078264 29226 95232 75417 0 2 620528 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 12 8 8 11 1059435 1078264 29226 75417 61014 0 2 552578 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 12 8 8 11 1059435 1078264 29226 61014 52307 0 2 497355 0 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 12 8 8 11 1059435 1078264 29226 52307 46594 0 3 460749 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 12 8 8 11 1059435 1078264 29226 46594 41118 0 3 435047 0 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 340 368 12 8 8 11 1059435 1078264 29226 41118 35892 0 3 408886 0 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 340 368 12 8 8 11 1059435 1078264 29226 35892 30859 0 3 382238 0 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 340 368 12 8 8 11 1059435 1078264 29226 30859 25984 0 3 354669 0 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 12 8 8 11 1059435 1078264 29226 25984 21258 0 3 325726 0 1000000 = true := by
  decide +kernel

private theorem part_17 : entry 340 368 12 8 8 11 1059435 1078264 29226 21258 17244 0 3 294937 0 1000000 = true := by
  decide +kernel

private theorem part_18 : entry 340 368 12 8 8 11 1059435 1078264 29226 17244 13095 2 3 265967 0 1000000 = true := by
  decide +kernel

private theorem part_19 : entry 340 368 12 8 8 11 1059435 1078264 29226 13095 7003 2 3 232201 0 1000000 = true := by
  decide +kernel

private theorem part_20 : entry 340 368 12 8 8 11 1059435 1078264 29226 7003 0 2 3 170702 0 1000000 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 340 368 12 8 8 11 1059435 1078264 29226 13095 0 1000000 :=
  ChainAt.cons part_19 (ChainAt.endAt part_20)

private theorem chain_9 : ChainAt 340 368 12 8 8 11 1059435 1078264 29226 75417 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))))))))))

private theorem covered : Covers 340 368 12 8 8 11 1059435 1078264 29226 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 340 8 12 11 1059435 1078264 29226 29 = true := by
  decide +kernel

theorem closeK8H11B12N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 11 ≤ B.card) (hu : B.card ≤ 12) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 11) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
