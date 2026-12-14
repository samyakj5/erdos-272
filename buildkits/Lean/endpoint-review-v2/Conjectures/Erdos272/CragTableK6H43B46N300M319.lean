module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 43 to 46. -/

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


private theorem part_0 : entry 300 319 46 6 6 43 948816 1081847 129990 254000 140569 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 46 6 6 43 948816 1081847 129990 140569 108662 0 3 753185 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 46 6 6 43 948816 1081847 129990 108662 99138 0 4 662613 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 46 6 6 43 948816 1081847 129990 99138 97041 0 4 633058 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 46 6 6 43 948816 1081847 129990 97041 0 0 4 626363 0 108901 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 46 6 6 43 948816 1081847 129990 97041 0 0 5 539110 108901 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 300 319 46 6 6 43 948816 1081847 129990 97041 0 1000000 :=
  ChainAt.split (mid:=108901) (ChainAt.endAt part_5) (ChainAt.endAt part_6)

private theorem covered : Covers 300 319 46 6 6 43 948816 1081847 129990 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 6 46 43 948816 1081847 129990 20 = true := by
  decide +kernel

theorem closeK6H43B46N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 43 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 43) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
