module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 47 to 48. -/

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


private theorem part_0 : entry 320 339 48 8 8 47 956684 1129855 127992 254000 157225 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 48 8 8 47 956684 1129855 127992 157225 118394 0 4 796367 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 48 8 8 47 956684 1129855 127992 118394 106107 0 6 691503 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 48 8 8 47 956684 1129855 127992 106107 102428 0 6 654816 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 48 8 8 47 956684 1129855 127992 102428 101146 0 7 643422 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 48 8 8 47 956684 1129855 127992 101146 97879 0 7 639404 0 114184 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 48 8 8 47 956684 1129855 127992 97879 89350 0 8 629047 0 57092 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 48 8 8 47 956684 1129855 127992 89350 0 2 8 601164 0 57092 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 48 8 8 47 956684 1129855 127992 97879 95404 0 7 590135 57092 114184 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 48 8 8 47 956684 1129855 127992 95404 90250 0 8 580707 57092 85638 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 48 8 8 47 956684 1129855 127992 90250 85256 2 8 560502 57092 85638 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 48 8 8 47 956684 1129855 127992 85256 0 2 8 540113 57092 85638 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 48 8 8 47 956684 1129855 127992 95404 93891 0 7 555528 85638 114184 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 48 8 8 47 956684 1129855 127992 93891 89839 2 6 548996 85638 99911 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 48 8 8 47 956684 1129855 127992 89839 86470 2 6 531029 85638 99911 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 48 8 8 47 956684 1129855 127992 86470 83717 2 6 515514 85638 99911 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 48 8 8 47 956684 1129855 127992 83717 81454 2 6 502404 85638 99911 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 48 8 8 47 956684 1129855 127992 81454 79333 2 8 491308 85638 99911 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 48 8 8 47 956684 1129855 127992 79333 0 2 8 480623 85638 99911 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 48 8 8 47 956684 1129855 127992 93891 90993 2 7 534203 99911 114184 = true := by
  decide +kernel

private theorem part_24 : entry 320 339 48 8 8 47 956684 1129855 127992 90993 88266 2 7 520537 99911 114184 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 48 8 8 47 956684 1129855 127992 88266 85878 2 7 507256 99911 114184 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 48 8 8 47 956684 1129855 127992 85878 83688 2 7 495256 99911 114184 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 48 8 8 47 956684 1129855 127992 83688 81732 2 8 483919 99911 114184 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 48 8 8 47 956684 1129855 127992 81732 79971 2 8 473500 99911 114184 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 48 8 8 47 956684 1129855 127992 79971 0 2 8 463862 99911 114184 = true := by
  decide +kernel

private theorem chain_16 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 93891 85638 114184 :=
  ChainAt.split (mid:=99911) (ChainAt.cons part_17 (ChainAt.cons part_18 (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.endAt part_22)))))) (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (ChainAt.endAt part_29)))))))

private theorem chain_11 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 95404 57092 114184 :=
  ChainAt.split (mid:=85638) (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.endAt part_14))) (ChainAt.cons part_15 (chain_16))

private theorem chain_7 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 97879 0 114184 :=
  ChainAt.split (mid:=57092) (ChainAt.cons part_8 (ChainAt.endAt part_9)) (ChainAt.cons part_10 (chain_11))

private theorem part_30 : entry 320 339 48 8 8 47 956684 1129855 127992 101146 96959 0 7 552552 114184 1000000 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 48 8 8 47 956684 1129855 127992 96959 95674 0 7 532857 114184 1000000 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 48 8 8 47 956684 1129855 127992 95674 94119 0 7 526622 114184 164249 = true := by
  decide +kernel

private theorem part_36 : entry 320 339 48 8 8 47 956684 1129855 127992 94119 91359 2 7 518948 114184 126700 = true := by
  decide +kernel

private theorem part_37 : entry 320 339 48 8 8 47 956684 1129855 127992 91359 88776 2 7 504954 114184 126700 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 48 8 8 47 956684 1129855 127992 88776 86530 2 7 491382 114184 126700 = true := by
  decide +kernel

private theorem part_39 : entry 320 339 48 8 8 47 956684 1129855 127992 86530 84483 2 7 479167 114184 126700 = true := by
  decide +kernel

private theorem part_40 : entry 320 339 48 8 8 47 956684 1129855 127992 84483 82670 2 7 467664 114184 126700 = true := by
  decide +kernel

private theorem part_41 : entry 320 339 48 8 8 47 956684 1129855 127992 82670 81024 2 8 457151 114184 126700 = true := by
  decide +kernel

private theorem part_42 : entry 320 339 48 8 8 47 956684 1129855 127992 81024 0 2 8 447315 114184 126700 = true := by
  decide +kernel

private theorem part_43 : entry 320 339 48 8 8 47 956684 1129855 127992 94119 90817 2 8 503034 126700 139216 = true := by
  decide +kernel

private theorem part_44 : entry 320 339 48 8 8 47 956684 1129855 127992 90817 87419 2 8 484888 126700 139216 = true := by
  decide +kernel

private theorem part_45 : entry 320 339 48 8 8 47 956684 1129855 127992 87419 84597 2 8 465190 126700 139216 = true := by
  decide +kernel

private theorem part_46 : entry 320 339 48 8 8 47 956684 1129855 127992 84597 0 2 8 447904 126700 139216 = true := by
  decide +kernel

private theorem chain_35 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 94119 114184 139216 :=
  ChainAt.split (mid:=126700) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.endAt part_42))))))) (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.endAt part_46))))

private theorem part_47 : entry 320 339 48 8 8 47 956684 1129855 127992 94119 90213 0 7 485224 139216 164249 = true := by
  decide +kernel

private theorem part_48 : entry 320 339 48 8 8 47 956684 1129855 127992 90213 88190 2 7 461613 139216 164249 = true := by
  decide +kernel

private theorem part_49 : entry 320 339 48 8 8 47 956684 1129855 127992 88190 0 2 8 448670 139216 164249 = true := by
  decide +kernel

private theorem chain_34 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 94119 114184 164249 :=
  ChainAt.split (mid:=139216) (chain_35) (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.endAt part_49)))

private theorem chain_33 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 95674 114184 164249 :=
  ChainAt.cons part_33 (chain_34)

private theorem part_50 : entry 320 339 48 8 8 47 956684 1129855 127992 95674 90359 0 7 452497 164249 1000000 = true := by
  decide +kernel

private theorem part_51 : entry 320 339 48 8 8 47 956684 1129855 127992 90359 0 0 8 412360 164249 1000000 = true := by
  decide +kernel

private theorem chain_50 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 95674 164249 1000000 :=
  ChainAt.cons part_50 (ChainAt.endAt part_51)

private theorem chain_32 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 95674 114184 1000000 :=
  ChainAt.split (mid:=164249) (chain_33) (chain_50)

private theorem chain_5 : ChainAt 320 339 48 8 8 47 956684 1129855 127992 101146 0 1000000 :=
  ChainAt.split (mid:=114184) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32)))

private theorem covered : Covers 320 339 48 8 8 47 956684 1129855 127992 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 320 8 48 47 956684 1129855 127992 20 = true := by
  decide +kernel

theorem closeK8H47B48N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 47 ≤ B.card) (hu : B.card ≤ 48) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 47) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
