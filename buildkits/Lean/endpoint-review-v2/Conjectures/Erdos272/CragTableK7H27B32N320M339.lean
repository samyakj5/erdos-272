module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 7 to 7 and 27 to 32. -/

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


private theorem part_0 : entry 320 339 32 7 7 27 997826 1188303 86572 254000 137211 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 32 7 7 27 997826 1188303 86572 137211 88710 0 3 744175 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 32 7 7 27 997826 1188303 86572 88710 66580 0 4 599019 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 32 7 7 27 997826 1188303 86572 66580 58151 0 4 519397 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 32 7 7 27 997826 1188303 86572 58151 55313 0 5 485625 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 32 7 7 27 997826 1188303 86572 55313 52239 0 5 473709 0 58767 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 32 7 7 27 997826 1188303 86572 52239 0 0 5 460452 0 58767 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 32 7 7 27 997826 1188303 86572 55313 51844 0 5 389472 58767 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 32 7 7 27 997826 1188303 86572 51844 0 0 5 367545 58767 1000000 = true := by
  decide +kernel

private theorem chain_5 : ChainAt 320 339 32 7 7 27 997826 1188303 86572 55313 0 1000000 :=
  ChainAt.split (mid:=58767) (ChainAt.cons part_6 (ChainAt.endAt part_7)) (ChainAt.cons part_8 (ChainAt.endAt part_9))

private theorem covered : Covers 320 339 32 7 7 27 997826 1188303 86572 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 320 7 32 27 997826 1188303 86572 20 = true := by
  decide +kernel

theorem closeK7H27B32N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 27 ≤ B.card) (hu : B.card ≤ 32) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
