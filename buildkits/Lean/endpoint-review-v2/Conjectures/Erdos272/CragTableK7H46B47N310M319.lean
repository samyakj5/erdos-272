module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 310 through 319, with avoiders of sizes 7 to 7 and 46 to 47. -/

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


private theorem part_0 : entry 310 319 47 7 7 46 953324 1115642 132653 254000 149775 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 310 319 47 7 7 46 953324 1115642 132653 149775 110090 0 4 777350 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 310 319 47 7 7 46 953324 1115642 132653 110090 99749 0 5 666931 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 310 319 47 7 7 46 953324 1115642 132653 99749 97446 0 6 634996 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 310 319 47 7 7 46 953324 1115642 132653 97446 91994 0 5 627661 0 109419 = true := by
  decide +kernel

private theorem part_7 : entry 310 319 47 7 7 46 953324 1115642 132653 91994 0 0 7 609945 0 54709 = true := by
  decide +kernel

private theorem part_8 : entry 310 319 47 7 7 46 953324 1115642 132653 91994 0 0 5 569464 54709 109419 = true := by
  decide +kernel

private theorem chain_6 : ChainAt 310 319 47 7 7 46 953324 1115642 132653 91994 0 109419 :=
  ChainAt.split (mid:=54709) (ChainAt.endAt part_7) (ChainAt.endAt part_8)

private theorem part_9 : entry 310 319 47 7 7 46 953324 1115642 132653 97446 93257 0 6 540443 109419 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 310 319 47 7 7 46 953324 1115642 132653 93257 91129 0 7 520384 109419 158802 = true := by
  decide +kernel

private theorem part_12 : entry 310 319 47 7 7 46 953324 1115642 132653 91129 0 0 7 509806 109419 158802 = true := by
  decide +kernel

private theorem part_13 : entry 310 319 47 7 7 46 953324 1115642 132653 93257 0 0 7 446112 158802 1000000 = true := by
  decide +kernel

private theorem chain_10 : ChainAt 310 319 47 7 7 46 953324 1115642 132653 93257 109419 1000000 :=
  ChainAt.split (mid:=158802) (ChainAt.cons part_11 (ChainAt.endAt part_12)) (ChainAt.endAt part_13)

private theorem chain_4 : ChainAt 310 319 47 7 7 46 953324 1115642 132653 97446 0 1000000 :=
  ChainAt.split (mid:=109419) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_9 (chain_10))

private theorem covered : Covers 310 319 47 7 7 46 953324 1115642 132653 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 310 7 47 46 953324 1115642 132653 10 = true := by
  decide +kernel

theorem closeK7H46B47N310M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 310 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 46 ≤ B.card) (hu : B.card ≤ 47) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 310) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 46) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
