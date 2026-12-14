module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 25 to 26. -/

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


private theorem part_0 : entry 300 319 26 7 7 25 1009541 1188869 74665 254000 134878 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 26 7 7 25 1009541 1188869 74665 134878 82710 0 3 737849 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 26 7 7 25 1009541 1188869 74665 82710 58857 0 4 578521 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 26 7 7 25 1009541 1188869 74665 58857 48754 0 5 488544 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 26 7 7 25 1009541 1188869 74665 48754 44925 0 5 444941 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 26 7 7 25 1009541 1188869 74665 44925 43607 0 5 427245 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 26 7 7 25 1009541 1188869 74665 43607 0 0 5 420980 0 45695 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 26 7 7 25 1009541 1188869 74665 43607 0 0 5 340793 45695 1000000 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 319 26 7 7 25 1009541 1188869 74665 43607 0 1000000 :=
  ChainAt.split (mid:=45695) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem covered : Covers 300 319 26 7 7 25 1009541 1188869 74665 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (chain_6))))))

private theorem checked : verify 300 7 26 25 1009541 1188869 74665 20 = true := by
  decide +kernel

theorem closeK7H25B26N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 25 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 25) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
