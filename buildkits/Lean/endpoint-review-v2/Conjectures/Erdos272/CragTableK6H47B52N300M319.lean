module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 47 to 52. -/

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


private theorem part_0 : entry 300 319 52 6 6 47 932227 1052647 145822 254000 156576 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 52 6 6 47 932227 1052647 145822 156576 124630 0 4 794728 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 52 6 6 47 932227 1052647 145822 124630 117323 0 4 709394 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 52 6 6 47 932227 1052647 145822 117323 115449 0 4 688383 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 52 6 6 47 932227 1052647 145822 115449 112409 0 5 682890 0 133188 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 52 6 6 47 932227 1052647 145822 112409 0 0 6 673884 0 66594 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 52 6 6 47 932227 1052647 145822 112409 110163 0 5 636394 66594 133188 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 52 6 6 47 932227 1052647 145822 110163 0 0 5 628407 66594 99891 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 52 6 6 47 932227 1052647 145822 110163 108864 0 5 604073 99891 133188 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 52 6 6 47 932227 1052647 145822 108864 0 0 5 598859 99891 133188 = true := by
  decide +kernel

private theorem chain_11 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 110163 99891 133188 :=
  ChainAt.cons part_11 (ChainAt.endAt part_12)

private theorem chain_9 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 110163 66594 133188 :=
  ChainAt.split (mid:=99891) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 112409 0 133188 :=
  ChainAt.split (mid:=66594) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_13 : entry 300 319 52 6 6 47 932227 1052647 145822 115449 111526 0 5 598214 133188 1000000 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 52 6 6 47 932227 1052647 145822 111526 109422 0 5 580895 133188 194473 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 52 6 6 47 932227 1052647 145822 109422 0 0 5 571323 133188 163830 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 52 6 6 47 932227 1052647 145822 109422 0 0 5 537122 163830 194473 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 109422 133188 194473 :=
  ChainAt.split (mid:=163830) (ChainAt.endAt part_17) (ChainAt.endAt part_18)

private theorem part_19 : entry 300 319 52 6 6 47 932227 1052647 145822 111526 0 0 5 505992 194473 1000000 = true := by
  decide +kernel

private theorem chain_14 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 111526 133188 1000000 :=
  ChainAt.split (mid:=194473) (ChainAt.cons part_15 (chain_16)) (ChainAt.endAt part_19)

private theorem chain_4 : ChainAt 300 319 52 6 6 47 932227 1052647 145822 115449 0 1000000 :=
  ChainAt.split (mid:=133188) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_13 (chain_14))

private theorem covered : Covers 300 319 52 6 6 47 932227 1052647 145822 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 6 52 47 932227 1052647 145822 20 = true := by
  decide +kernel

theorem closeK6H47B52N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 47 ≤ B.card) (hu : B.card ≤ 52) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 47) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
