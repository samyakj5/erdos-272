module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 39 to 42. -/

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


private theorem part_0 : entry 300 319 42 6 6 39 960097 1084901 119240 254000 136283 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 42 6 6 39 960097 1084901 119240 136283 101014 0 3 741665 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 42 6 6 39 960097 1084901 119240 101014 88875 0 4 638988 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 42 6 6 39 960097 1084901 119240 88875 86086 0 4 599573 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 42 6 6 39 960097 1084901 119240 86086 0 0 4 590143 0 95137 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 42 6 6 39 960097 1084901 119240 86086 0 0 5 502354 95137 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 300 319 42 6 6 39 960097 1084901 119240 86086 0 1000000 :=
  ChainAt.split (mid:=95137) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 300 319 42 6 6 39 960097 1084901 119240 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 6 42 39 960097 1084901 119240 20 = true := by
  decide +kernel

theorem closeK6H39B42N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 39 ≤ B.card) (hu : B.card ≤ 42) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 39) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
