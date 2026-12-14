module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 32 to 35. -/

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


private theorem part_0 : entry 340 368 35 8 8 32 996953 1220512 87480 254000 144759 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 35 8 8 32 996953 1220512 87480 144759 93871 0 4 764279 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 35 8 8 32 996953 1220512 87480 93871 70801 0 5 616102 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 35 8 8 32 996953 1220512 87480 70801 62070 0 5 535504 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 340 368 35 8 8 32 996953 1220512 87480 62070 59422 0 6 501612 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 340 368 35 8 8 32 996953 1220512 87480 59422 52619 2 6 490867 0 63448 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 35 8 8 32 996953 1220512 87480 52619 0 2 6 462111 0 63448 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 35 8 8 32 996953 1220512 87480 59422 55287 0 6 405630 63448 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 340 368 35 8 8 32 996953 1220512 87480 55287 0 2 6 380275 63448 1000000 = true := by
  decide +kernel

private theorem chain_5 : ChainAt 340 368 35 8 8 32 996953 1220512 87480 59422 0 1000000 :=
  ChainAt.split (mid:=63448) (ChainAt.cons part_6 (ChainAt.endAt part_7)) (ChainAt.cons part_8 (ChainAt.endAt part_9))

private theorem covered : Covers 340 368 35 8 8 32 996953 1220512 87480 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 340 8 35 32 996953 1220512 87480 29 = true := by
  decide +kernel

theorem closeK8H32B35N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 32 ≤ B.card) (hu : B.card ≤ 35) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 32) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
