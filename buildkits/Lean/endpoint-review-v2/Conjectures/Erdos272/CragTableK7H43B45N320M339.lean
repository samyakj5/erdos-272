module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 43 to 45. -/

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


private theorem part_0 : entry 320 339 45 7 7 43 962374 1139387 120395 254000 144680 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 45 7 7 43 962374 1139387 120395 144680 103327 0 4 764071 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 45 7 7 43 962374 1139387 120395 103327 90844 0 5 646225 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 45 7 7 43 962374 1139387 120395 90844 87857 0 5 606141 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 45 7 7 43 962374 1139387 120395 87857 0 0 5 596148 0 97330 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 45 7 7 43 962374 1139387 120395 87857 83766 0 6 508391 97330 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 45 7 7 43 962374 1139387 120395 83766 0 0 6 487804 97330 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 320 339 45 7 7 43 962374 1139387 120395 87857 0 1000000 :=
  ChainAt.split (mid:=97330) (ChainAt.endAt part_5) (ChainAt.cons part_6 (ChainAt.endAt part_7))

private theorem covered : Covers 320 339 45 7 7 43 962374 1139387 120395 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 7 45 43 962374 1139387 120395 20 = true := by
  decide +kernel

theorem closeK7H43B45N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 43 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 43) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
