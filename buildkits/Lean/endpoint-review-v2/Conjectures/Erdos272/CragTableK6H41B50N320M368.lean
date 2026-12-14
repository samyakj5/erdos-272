module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 368, with avoiders of sizes 6 to 6 and 41 to 50. -/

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


private theorem part_0 : entry 320 368 50 6 6 41 946761 1097219 123368 254000 148447 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 368 50 6 6 41 946761 1097219 123368 148447 114226 0 3 773911 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 368 50 6 6 41 946761 1097219 123368 114226 103162 0 4 679281 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 368 50 6 6 41 946761 1097219 123368 103162 100441 0 4 645711 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 368 50 6 6 41 946761 1097219 123368 100441 97385 0 4 637183 0 113272 = true := by
  decide +kernel

private theorem part_7 : entry 320 368 50 6 6 41 946761 1097219 123368 97385 0 0 4 627466 0 56636 = true := by
  decide +kernel

private theorem part_8 : entry 320 368 50 6 6 41 946761 1097219 123368 97385 0 0 4 588625 56636 113272 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 320 368 50 6 6 41 946761 1097219 123368 97385 0 113272 :=
  ChainAt.split (mid:=56636) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 320 368 50 6 6 41 946761 1097219 123368 100441 96800 0 4 550254 113272 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 320 368 50 6 6 41 946761 1097219 123368 96800 0 0 4 533124 113272 1000000 = true := by
  decide +kernel

private theorem chain_4 : ChainAt 320 368 50 6 6 41 946761 1097219 123368 100441 0 1000000 :=
  ChainAt.split (mid:=113272) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (ChainAt.endAt part_10))

private theorem covered : Covers 320 368 50 6 6 41 946761 1097219 123368 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 6 50 41 946761 1097219 123368 49 = true := by
  decide +kernel

theorem closeK6H41B50N320M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 368) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 41 ≤ B.card) (hu : B.card ≤ 50) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 41) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
