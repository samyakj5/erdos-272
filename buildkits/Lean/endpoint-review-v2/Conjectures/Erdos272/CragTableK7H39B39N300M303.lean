module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 39 to 39. -/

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


private theorem part_0 : entry 300 303 39 7 7 39 971231 1118836 116491 254000 143098 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 39 7 7 39 971231 1118836 116491 143098 98677 0 4 759900 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 39 7 7 39 971231 1118836 116491 98677 84750 0 5 631592 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 39 7 7 39 971231 1118836 116491 84750 81031 0 6 585572 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 39 7 7 39 971231 1118836 116491 81031 74541 0 6 572653 0 88942 = true := by
  decide +kernel

private theorem part_6 : entry 300 303 39 7 7 39 971231 1118836 116491 74541 0 0 6 549378 0 88942 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 39 7 7 39 971231 1118836 116491 81031 76446 0 6 484897 88942 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 39 7 7 39 971231 1118836 116491 76446 75036 0 6 460802 88942 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 39 7 7 39 971231 1118836 116491 75036 0 0 6 453068 88942 126184 = true := by
  decide +kernel

private theorem part_11 : entry 300 303 39 7 7 39 971231 1118836 116491 75036 0 0 6 381904 126184 1000000 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 300 303 39 7 7 39 971231 1118836 116491 75036 88942 1000000 :=
  ChainAt.split (mid:=126184) (ChainAt.endAt part_10) (ChainAt.endAt part_11)

private theorem chain_4 : ChainAt 300 303 39 7 7 39 971231 1118836 116491 81031 0 1000000 :=
  ChainAt.split (mid:=88942) (ChainAt.cons part_5 (ChainAt.endAt part_6)) (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))

private theorem covered : Covers 300 303 39 7 7 39 971231 1118836 116491 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 39 39 971231 1118836 116491 4 = true := by
  decide +kernel

theorem closeK7H39B39N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 39 ≤ B.card) (hu : B.card ≤ 39) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 39) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
