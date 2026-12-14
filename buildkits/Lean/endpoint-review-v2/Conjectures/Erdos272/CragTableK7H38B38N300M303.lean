module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 38 to 38. -/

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


private theorem part_0 : entry 300 303 38 7 7 38 974111 1104502 113627 254000 140420 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 38 7 7 38 974111 1104502 113627 140420 96769 0 4 752788 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 38 7 7 38 974111 1104502 113627 96769 81940 0 5 625489 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 38 7 7 38 974111 1104502 113627 81940 78221 0 5 575838 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 38 7 7 38 974111 1104502 113627 78221 72400 0 6 562695 0 85538 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 38 7 7 38 974111 1104502 113627 72400 0 0 7 541479 0 42769 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 38 7 7 38 974111 1104502 113627 72400 0 0 6 499856 42769 85538 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 300 303 38 7 7 38 974111 1104502 113627 72400 0 85538 :=
  ChainAt.split (mid:=42769) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 300 303 38 7 7 38 974111 1104502 113627 78221 74040 0 6 475039 85538 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 38 7 7 38 974111 1104502 113627 74040 72684 0 6 452742 85538 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 38 7 7 38 974111 1104502 113627 72684 71436 0 6 445210 85538 121680 = true := by
  decide +kernel

private theorem part_14 : entry 300 303 38 7 7 38 974111 1104502 113627 71436 0 0 6 438136 85538 103609 = true := by
  decide +kernel

private theorem part_15 : entry 300 303 38 7 7 38 974111 1104502 113627 71436 0 0 7 405709 103609 121680 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 300 303 38 7 7 38 974111 1104502 113627 71436 85538 121680 :=
  ChainAt.split (mid:=103609) (ChainAt.endAt part_14) (ChainAt.endAt part_15)

private theorem part_16 : entry 300 303 38 7 7 38 974111 1104502 113627 72684 0 0 7 374378 121680 1000000 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 300 303 38 7 7 38 974111 1104502 113627 72684 85538 1000000 :=
  ChainAt.split (mid:=121680) (ChainAt.cons part_12 (chain_13)) (ChainAt.endAt part_16)

private theorem chain_4 : ChainAt 300 303 38 7 7 38 974111 1104502 113627 78221 0 1000000 :=
  ChainAt.split (mid:=85538) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11)))

private theorem covered : Covers 300 303 38 7 7 38 974111 1104502 113627 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 38 38 974111 1104502 113627 4 = true := by
  decide +kernel

theorem closeK7H38B38N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 38 ≤ B.card) (hu : B.card ≤ 38) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 38) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
