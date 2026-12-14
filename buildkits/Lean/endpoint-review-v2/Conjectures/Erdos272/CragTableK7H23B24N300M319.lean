module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 23 to 24. -/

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


private theorem part_0 : entry 300 319 24 7 7 23 1015601 1192194 68916 254000 140288 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 24 7 7 23 1015601 1192194 68916 140288 85190 0 2 752435 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 24 7 7 23 1015601 1192194 68916 85190 57334 0 4 587081 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 24 7 7 23 1015601 1192194 68916 57334 45160 0 4 482225 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 24 7 7 23 1015601 1192194 68916 45160 39951 0 5 428352 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 24 7 7 23 1015601 1192194 68916 39951 37859 0 5 403089 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 24 7 7 23 1015601 1192194 68916 37859 0 2 5 392482 0 39413 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 24 7 7 23 1015601 1192194 68916 37859 0 0 5 315077 39413 1000000 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 319 24 7 7 23 1015601 1192194 68916 37859 0 1000000 :=
  ChainAt.split (mid:=39413) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem covered : Covers 300 319 24 7 7 23 1015601 1192194 68916 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 300 7 24 23 1015601 1192194 68916 20 = true := by
  decide +kernel

theorem closeK7H23B24N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 23 ≤ B.card) (hu : B.card ≤ 24) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 23) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
