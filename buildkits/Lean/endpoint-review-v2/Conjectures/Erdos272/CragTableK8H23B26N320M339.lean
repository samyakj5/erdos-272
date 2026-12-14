module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 23 to 26. -/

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


private theorem part_0 : entry 320 339 26 8 8 23 1017000 1209768 70465 254000 155925 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 26 8 8 23 1017000 1209768 70465 155925 101220 0 3 793081 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 26 8 8 23 1017000 1209768 70465 101220 72540 0 4 639636 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 26 8 8 23 1017000 1209768 70465 72540 58923 0 4 542000 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 26 8 8 23 1017000 1209768 70465 58923 52466 0 4 488816 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 26 8 8 23 1017000 1209768 70465 52466 48423 0 5 461444 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 26 8 8 23 1017000 1209768 70465 48423 46761 0 5 443439 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 26 8 8 23 1017000 1209768 70465 46761 37555 2 5 435820 0 49180 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 26 8 8 23 1017000 1209768 70465 37555 30648 2 5 390917 0 49180 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 26 8 8 23 1017000 1209768 70465 30648 25342 2 6 353466 0 49180 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 26 8 8 23 1017000 1209768 70465 25342 0 2 6 321718 0 49180 = true := by
  decide +kernel

private theorem chain_9 : ChainAt 320 339 26 8 8 23 1017000 1209768 70465 37555 0 49180 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.endAt part_11))

private theorem part_12 : entry 320 339 26 8 8 23 1017000 1209768 70465 46761 42940 2 5 354347 49180 1000000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 26 8 8 23 1017000 1209768 70465 42940 37722 2 6 327866 49180 1000000 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 26 8 8 23 1017000 1209768 70465 37722 30879 2 6 286922 49180 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 26 8 8 23 1017000 1209768 70465 30879 0 2 6 218571 49180 1000000 = true := by
  decide +kernel

private theorem chain_13 : ChainAt 320 339 26 8 8 23 1017000 1209768 70465 42940 49180 1000000 :=
  ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.endAt part_15))

private theorem chain_7 : ChainAt 320 339 26 8 8 23 1017000 1209768 70465 46761 0 1000000 :=
  ChainAt.split (mid:=49180) (ChainAt.cons part_8 (chain_9)) (ChainAt.cons part_12 (chain_13))

private theorem covered : Covers 320 339 26 8 8 23 1017000 1209768 70465 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (chain_7)))))))

private theorem checked : verify 320 8 26 23 1017000 1209768 70465 20 = true := by
  decide +kernel

theorem closeK8H23B26N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 23 ≤ B.card) (hu : B.card ≤ 26) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 23) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
