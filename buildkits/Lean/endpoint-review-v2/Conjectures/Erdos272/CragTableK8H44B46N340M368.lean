module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 44 to 46. -/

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


private theorem part_0 : entry 340 368 46 8 8 44 968668 1173842 113960 254000 148775 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 46 8 8 44 968668 1173842 113960 148775 105968 0 4 774762 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 46 8 8 44 968668 1173842 113960 105968 90635 0 6 654389 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 46 8 8 44 968668 1173842 113960 90635 86828 0 6 605447 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 46 8 8 44 968668 1173842 113960 86828 83312 0 7 592666 0 96055 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 46 8 8 44 968668 1173842 113960 83312 0 2 8 580611 0 48027 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 46 8 8 44 968668 1173842 113960 83312 80897 0 7 540749 48027 96055 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 46 8 8 44 968668 1173842 113960 80897 0 2 8 530778 48027 72041 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 46 8 8 44 968668 1173842 113960 80897 76856 2 7 505138 72041 96055 = true := by
  decide +kernel

private theorem part_12 : entry 340 368 46 8 8 44 968668 1173842 113960 76856 0 2 7 485902 72041 96055 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 340 368 46 8 8 44 968668 1173842 113960 80897 72041 96055 :=
  ChainAt.cons part_11 (ChainAt.endAt part_12)

private theorem chain_9 : ChainAt 340 368 46 8 8 44 968668 1173842 113960 80897 48027 96055 :=
  ChainAt.split (mid:=72041) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 340 368 46 8 8 44 968668 1173842 113960 83312 0 96055 :=
  ChainAt.split (mid:=48027) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_13 : entry 340 368 46 8 8 44 968668 1173842 113960 86828 82137 0 7 504887 96055 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 340 368 46 8 8 44 968668 1173842 113960 82137 80643 0 7 481050 96055 1000000 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 46 8 8 44 968668 1173842 113960 80643 79243 0 7 473139 96055 136498 = true := by
  decide +kernel

private theorem part_17 : entry 340 368 46 8 8 44 968668 1173842 113960 79243 0 0 7 465571 96055 136498 = true := by
  decide +kernel

private theorem part_18 : entry 340 368 46 8 8 44 968668 1173842 113960 80643 0 0 7 400999 136498 1000000 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 340 368 46 8 8 44 968668 1173842 113960 80643 96055 1000000 :=
  ChainAt.split (mid:=136498) (ChainAt.cons part_16 (ChainAt.endAt part_17)) (ChainAt.endAt part_18)

private theorem chain_4 : ChainAt 340 368 46 8 8 44 968668 1173842 113960 86828 0 1000000 :=
  ChainAt.split (mid:=96055) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_13 (ChainAt.cons part_14 (chain_15)))

private theorem covered : Covers 340 368 46 8 8 44 968668 1173842 113960 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 8 46 44 968668 1173842 113960 29 = true := by
  decide +kernel

theorem closeK8H44B46N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 44 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
