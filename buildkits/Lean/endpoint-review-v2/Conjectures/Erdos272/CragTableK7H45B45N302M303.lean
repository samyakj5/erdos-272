module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 302 through 303, with avoiders of sizes 7 to 7 and 45 to 45. -/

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


private theorem part_0 : entry 302 303 45 7 7 45 955363 1096138 133450 254000 150233 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 302 303 45 7 7 45 955363 1096138 133450 150233 109672 0 4 778533 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 302 303 45 7 7 45 955363 1096138 133450 109672 98187 0 5 665670 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 302 303 45 7 7 45 955363 1096138 133450 98187 95843 0 6 630031 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 302 303 45 7 7 45 955363 1096138 133450 95843 89260 0 6 622505 0 107372 = true := by
  decide +kernel

private theorem part_6 : entry 302 303 45 7 7 45 955363 1096138 133450 89260 0 0 6 600863 0 107372 = true := by
  decide +kernel

private theorem part_7 : entry 302 303 45 7 7 45 955363 1096138 133450 95843 91587 0 6 535155 107372 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 302 303 45 7 7 45 955363 1096138 133450 91587 89539 0 7 514603 107372 155675 = true := by
  decide +kernel

private theorem part_11 : entry 302 303 45 7 7 45 955363 1096138 133450 89539 0 0 7 504332 107372 131523 = true := by
  decide +kernel

private theorem part_12 : entry 302 303 45 7 7 45 955363 1096138 133450 89539 0 0 7 470131 131523 155675 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 302 303 45 7 7 45 955363 1096138 133450 89539 107372 155675 :=
  ChainAt.split (mid:=131523) (ChainAt.endAt part_11) (ChainAt.endAt part_12)

private theorem part_13 : entry 302 303 45 7 7 45 955363 1096138 133450 91587 0 0 7 440493 155675 1000000 = true := by
  decide +kernel

private theorem chain_8 : ChainAt 302 303 45 7 7 45 955363 1096138 133450 91587 107372 1000000 :=
  ChainAt.split (mid:=155675) (ChainAt.cons part_9 (chain_10)) (ChainAt.endAt part_13)

private theorem chain_4 : ChainAt 302 303 45 7 7 45 955363 1096138 133450 95843 0 1000000 :=
  ChainAt.split (mid:=107372) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (chain_8))

private theorem covered : Covers 302 303 45 7 7 45 955363 1096138 133450 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 302 7 45 45 955363 1096138 133450 2 = true := by
  decide +kernel

theorem closeK7H45B45N302M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 302 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 45 ≤ B.card) (hu : B.card ≤ 45) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 302) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 45) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
