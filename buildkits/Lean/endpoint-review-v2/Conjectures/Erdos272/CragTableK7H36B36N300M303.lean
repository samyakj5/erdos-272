module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 36 to 36. -/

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


private theorem part_0 : entry 300 303 36 7 7 36 979906 1121936 107865 254000 135064 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 36 7 7 36 979906 1121936 107865 135064 91814 0 4 738356 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 36 7 7 36 979906 1121936 107865 91814 76439 0 5 609351 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 36 7 7 36 979906 1121936 107865 76439 72409 0 5 556287 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 36 7 7 36 979906 1121936 107865 72409 66914 0 6 541513 0 78585 = true := by
  decide +kernel

private theorem part_6 : entry 300 303 36 7 7 36 979906 1121936 107865 66914 0 0 6 520689 0 78585 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 36 7 7 36 979906 1121936 107865 72409 68092 0 6 454266 78585 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 36 7 7 36 979906 1121936 107865 68092 66739 0 6 430307 78585 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 36 7 7 36 979906 1121936 107865 66739 0 0 6 422451 78585 111203 = true := by
  decide +kernel

private theorem part_11 : entry 300 303 36 7 7 36 979906 1121936 107865 66739 0 0 7 353108 111203 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 303 36 7 7 36 979906 1121936 107865 66739 78585 1000000 :=
  ChainAt.split (mid:=111203) (ChainAt.endAt part_10) (ChainAt.endAt part_11)

private theorem chain_4 : ChainAt 300 303 36 7 7 36 979906 1121936 107865 72409 0 1000000 :=
  ChainAt.split (mid:=78585) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))

private theorem covered : Covers 300 303 36 7 7 36 979906 1121936 107865 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 36 36 979906 1121936 107865 4 = true := by
  decide +kernel

theorem closeK7H36B36N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 36 ≤ B.card) (hu : B.card ≤ 36) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 36) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
