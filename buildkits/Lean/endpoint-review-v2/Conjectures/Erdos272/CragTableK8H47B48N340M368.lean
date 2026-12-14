module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 340 through 368, with avoiders of sizes 8 to 8 and 47 to 48. -/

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


private theorem part_0 : entry 340 368 48 8 8 47 963637 1166472 118679 254000 151857 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 340 368 48 8 8 47 963637 1166472 118679 151857 108975 0 5 782711 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 340 368 48 8 8 47 963637 1166472 118679 108975 94458 0 6 663562 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 340 368 48 8 8 47 963637 1166472 118679 94458 90843 0 7 618015 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 340 368 48 8 8 47 963637 1166472 118679 90843 86920 0 7 606138 0 101055 = true := by
  decide +kernel

private theorem part_7 : entry 340 368 48 8 8 47 963637 1166472 118679 86920 0 0 8 592978 0 50527 = true := by
  decide +kernel

private theorem part_8 : entry 340 368 48 8 8 47 963637 1166472 118679 86920 84652 0 7 553040 50527 101055 = true := by
  decide +kernel

private theorem part_10 : entry 340 368 48 8 8 47 963637 1166472 118679 84652 0 2 8 543869 50527 75791 = true := by
  decide +kernel

private theorem part_11 : entry 340 368 48 8 8 47 963637 1166472 118679 84652 0 2 7 518182 75791 101055 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 340 368 48 8 8 47 963637 1166472 118679 84652 50527 101055 :=
  ChainAt.split (mid:=75791) (ChainAt.endAt part_10) (ChainAt.endAt part_11)

private theorem chain_6 : ChainAt 340 368 48 8 8 47 963637 1166472 118679 86920 0 101055 :=
  ChainAt.split (mid:=50527) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_12 : entry 340 368 48 8 8 47 963637 1166472 118679 90843 86138 0 7 518484 101055 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 340 368 48 8 8 47 963637 1166472 118679 86138 84786 0 7 495099 101055 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 340 368 48 8 8 47 963637 1166472 118679 84786 83442 0 7 488116 101055 144062 = true := by
  decide +kernel

private theorem part_16 : entry 340 368 48 8 8 47 963637 1166472 118679 83442 0 0 7 481046 101055 144062 = true := by
  decide +kernel

private theorem part_17 : entry 340 368 48 8 8 47 963637 1166472 118679 84786 0 0 7 415303 144062 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 340 368 48 8 8 47 963637 1166472 118679 84786 101055 1000000 :=
  ChainAt.split (mid:=144062) (ChainAt.cons part_15 (ChainAt.endAt part_16)) (ChainAt.endAt part_17)

private theorem chain_4 : ChainAt 340 368 48 8 8 47 963637 1166472 118679 90843 0 1000000 :=
  ChainAt.split (mid:=101055) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_12 (ChainAt.cons part_13 (chain_14)))

private theorem covered : Covers 340 368 48 8 8 47 963637 1166472 118679 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 340 8 48 47 963637 1166472 118679 29 = true := by
  decide +kernel

theorem closeK8H47B48N340M368 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 340 ≤ n) (hm : n ≤ 368) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 47 ≤ B.card) (hu : B.card ≤ 48) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 340) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 47) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
