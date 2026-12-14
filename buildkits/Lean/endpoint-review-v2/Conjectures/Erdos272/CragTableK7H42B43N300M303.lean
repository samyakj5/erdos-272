module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 303, with avoiders of sizes 7 to 7 and 42 to 43. -/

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


private theorem part_0 : entry 300 303 43 7 7 42 959818 1106736 127841 254000 147153 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 303 43 7 7 42 959818 1106736 127841 147153 107579 0 4 770545 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 303 43 7 7 42 959818 1106736 127841 107579 95832 0 5 659319 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 303 43 7 7 42 959818 1106736 127841 95832 93012 0 6 622469 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 303 43 7 7 42 959818 1106736 127841 93012 87647 0 5 613292 0 103783 = true := by
  decide +kernel

private theorem part_7 : entry 300 303 43 7 7 42 959818 1106736 127841 87647 0 0 7 595439 0 51891 = true := by
  decide +kernel

private theorem part_8 : entry 300 303 43 7 7 42 959818 1106736 127841 87647 86117 0 5 554724 51891 103783 = true := by
  decide +kernel

private theorem part_10 : entry 300 303 43 7 7 42 959818 1106736 127841 86117 0 0 7 548560 51891 77837 = true := by
  decide +kernel

private theorem part_12 : entry 300 303 43 7 7 42 959818 1106736 127841 86117 0 0 7 522593 77837 90810 = true := by
  decide +kernel

private theorem part_14 : entry 300 303 43 7 7 42 959818 1106736 127841 86117 0 0 6 507780 90810 97296 = true := by
  decide +kernel

private theorem part_16 : entry 300 303 43 7 7 42 959818 1106736 127841 86117 84865 0 7 499808 97296 100539 = true := by
  decide +kernel

private theorem part_17 : entry 300 303 43 7 7 42 959818 1106736 127841 84865 84612 0 7 493485 97296 100539 = true := by
  decide +kernel

private theorem part_18 : entry 300 303 43 7 7 42 959818 1106736 127841 84612 0 0 7 492195 97296 100539 = true := by
  decide +kernel

private theorem part_19 : entry 300 303 43 7 7 42 959818 1106736 127841 86117 84813 0 7 495662 100539 103783 = true := by
  decide +kernel

private theorem part_20 : entry 300 303 43 7 7 42 959818 1106736 127841 84813 0 0 7 488948 100539 103783 = true := by
  decide +kernel

private theorem chain_15 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86117 97296 103783 :=
  ChainAt.split (mid:=100539) (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.endAt part_18))) (ChainAt.cons part_19 (ChainAt.endAt part_20))

private theorem chain_13 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86117 90810 103783 :=
  ChainAt.split (mid:=97296) (ChainAt.endAt part_14) (chain_15)

private theorem chain_11 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86117 77837 103783 :=
  ChainAt.split (mid:=90810) (ChainAt.endAt part_12) (chain_13)

private theorem chain_9 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86117 51891 103783 :=
  ChainAt.split (mid:=77837) (ChainAt.endAt part_10) (chain_11)

private theorem chain_6 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 87647 0 103783 :=
  ChainAt.split (mid:=51891) (ChainAt.endAt part_7) (ChainAt.cons part_8 (chain_9))

private theorem part_21 : entry 300 303 43 7 7 42 959818 1106736 127841 93012 88608 0 6 525750 103783 1000000 = true := by
  decide +kernel

private theorem part_23 : entry 300 303 43 7 7 42 959818 1106736 127841 88608 86472 0 6 504153 103783 150156 = true := by
  decide +kernel

private theorem part_26 : entry 300 303 43 7 7 42 959818 1106736 127841 86472 85057 0 7 493243 103783 115376 = true := by
  decide +kernel

private theorem part_29 : entry 300 303 43 7 7 42 959818 1106736 127841 85057 0 0 7 485843 103783 106681 = true := by
  decide +kernel

private theorem part_30 : entry 300 303 43 7 7 42 959818 1106736 127841 85057 0 0 7 481831 106681 109579 = true := by
  decide +kernel

private theorem chain_28 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 85057 103783 109579 :=
  ChainAt.split (mid:=106681) (ChainAt.endAt part_29) (ChainAt.endAt part_30)

private theorem part_31 : entry 300 303 43 7 7 42 959818 1106736 127841 85057 0 0 7 477711 109579 115376 = true := by
  decide +kernel

private theorem chain_27 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 85057 103783 115376 :=
  ChainAt.split (mid:=109579) (chain_28) (ChainAt.endAt part_31)

private theorem part_32 : entry 300 303 43 7 7 42 959818 1106736 127841 86472 0 0 7 477106 115376 126969 = true := by
  decide +kernel

private theorem chain_25 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86472 103783 126969 :=
  ChainAt.split (mid:=115376) (ChainAt.cons part_26 (chain_27)) (ChainAt.endAt part_32)

private theorem part_33 : entry 300 303 43 7 7 42 959818 1106736 127841 86472 0 0 7 459045 126969 150156 = true := by
  decide +kernel

private theorem chain_24 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 86472 103783 150156 :=
  ChainAt.split (mid:=126969) (chain_25) (ChainAt.endAt part_33)

private theorem part_34 : entry 300 303 43 7 7 42 959818 1106736 127841 88608 0 0 7 430378 150156 1000000 = true := by
  decide +kernel

private theorem chain_22 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 88608 103783 1000000 :=
  ChainAt.split (mid:=150156) (ChainAt.cons part_23 (chain_24)) (ChainAt.endAt part_34)

private theorem chain_4 : ChainAt 300 303 43 7 7 42 959818 1106736 127841 93012 0 1000000 :=
  ChainAt.split (mid:=103783) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_21 (chain_22))

private theorem covered : Covers 300 303 43 7 7 42 959818 1106736 127841 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 300 7 43 42 959818 1106736 127841 4 = true := by
  decide +kernel

theorem closeK7H42B43N300M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 303) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 42 ≤ B.card) (hu : B.card ≤ 43) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 42) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
