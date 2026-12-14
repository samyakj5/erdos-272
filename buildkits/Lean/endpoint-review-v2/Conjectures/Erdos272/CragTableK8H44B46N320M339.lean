module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 44 to 46. -/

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


private theorem part_0 : entry 320 339 46 8 8 44 961973 1132287 122936 254000 160838 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 320 339 46 8 8 44 961973 1132287 122936 160838 117412 0 4 805427 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 46 8 8 44 961973 1132287 122936 117412 102676 0 6 688643 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 46 8 8 44 961973 1132287 122936 102676 98360 0 6 644196 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 320 339 46 8 8 44 961973 1132287 122936 98360 93993 0 7 630582 0 110590 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 46 8 8 44 961973 1132287 122936 93993 85746 0 7 616500 0 55295 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 46 8 8 44 961973 1132287 122936 85746 80688 2 8 588983 0 55295 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 46 8 8 44 961973 1132287 122936 80688 0 2 8 571447 0 55295 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 46 8 8 44 961973 1132287 122936 93993 91379 0 7 576741 55295 110590 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 46 8 8 44 961973 1132287 122936 91379 86044 2 7 566550 55295 82942 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 46 8 8 44 961973 1132287 122936 86044 80719 2 7 545090 55295 82942 = true := by
  decide +kernel

private theorem part_14 : entry 320 339 46 8 8 44 961973 1132287 122936 80719 75956 2 7 522681 55295 82942 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 46 8 8 44 961973 1132287 122936 75956 0 2 7 501678 55295 82942 = true := by
  decide +kernel

private theorem chain_12 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 91379 55295 82942 :=
  ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.endAt part_15)))

private theorem part_16 : entry 320 339 46 8 8 44 961973 1132287 122936 91379 89693 0 7 540712 82942 110590 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 46 8 8 44 961973 1132287 122936 89693 88146 2 7 533230 82942 110590 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 46 8 8 44 961973 1132287 122936 88146 84268 2 7 526253 82942 96766 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 46 8 8 44 961973 1132287 122936 84268 80324 2 7 508257 82942 96766 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 46 8 8 44 961973 1132287 122936 80324 77140 2 7 489131 82942 96766 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 46 8 8 44 961973 1132287 122936 77140 74127 2 7 473000 82942 96766 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 46 8 8 44 961973 1132287 122936 74127 0 2 7 457091 82942 96766 = true := by
  decide +kernel

private theorem part_24 : entry 320 339 46 8 8 44 961973 1132287 122936 88146 84393 2 7 510485 96766 110590 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 46 8 8 44 961973 1132287 122936 84393 81247 2 7 491768 96766 110590 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 46 8 8 44 961973 1132287 122936 81247 78554 2 7 475360 96766 110590 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 46 8 8 44 961973 1132287 122936 78554 75922 2 7 460722 96766 110590 = true := by
  decide +kernel

private theorem part_28 : entry 320 339 46 8 8 44 961973 1132287 122936 75922 0 2 7 445817 96766 110590 = true := by
  decide +kernel

private theorem chain_18 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 88146 82942 110590 :=
  ChainAt.split (mid:=96766) (ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.endAt part_23))))) (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.endAt part_28)))))

private theorem chain_16 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 91379 82942 110590 :=
  ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18))

private theorem chain_11 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 91379 55295 110590 :=
  ChainAt.split (mid:=82942) (chain_12) (chain_16)

private theorem chain_6 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 93993 0 110590 :=
  ChainAt.split (mid:=55295) (ChainAt.cons part_7 (ChainAt.cons part_8 (ChainAt.endAt part_9))) (ChainAt.cons part_10 (chain_11))

private theorem part_29 : entry 320 339 46 8 8 44 961973 1132287 122936 98360 93195 0 7 543448 110590 1000000 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 46 8 8 44 961973 1132287 122936 93195 91567 0 7 518684 110590 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 46 8 8 44 961973 1132287 122936 91567 89996 0 7 510558 110590 157259 = true := by
  decide +kernel

private theorem part_34 : entry 320 339 46 8 8 44 961973 1132287 122936 89996 88728 2 7 502556 110590 133924 = true := by
  decide +kernel

private theorem part_35 : entry 320 339 46 8 8 44 961973 1132287 122936 88728 87316 2 7 495974 110590 133924 = true := by
  decide +kernel

private theorem part_37 : entry 320 339 46 8 8 44 961973 1132287 122936 87316 84068 2 7 488510 110590 122257 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 46 8 8 44 961973 1132287 122936 84068 80953 2 7 470747 110590 122257 = true := by
  decide +kernel

private theorem part_39 : entry 320 339 46 8 8 44 961973 1132287 122936 80953 78346 2 7 452838 110590 122257 = true := by
  decide +kernel

private theorem part_40 : entry 320 339 46 8 8 44 961973 1132287 122936 78346 75951 2 7 437087 110590 122257 = true := by
  decide +kernel

private theorem part_41 : entry 320 339 46 8 8 44 961973 1132287 122936 75951 0 2 7 421909 110590 122257 = true := by
  decide +kernel

private theorem part_42 : entry 320 339 46 8 8 44 961973 1132287 122936 87316 82617 2 7 471564 122257 133924 = true := by
  decide +kernel

private theorem part_43 : entry 320 339 46 8 8 44 961973 1132287 122936 82617 78614 2 7 443240 122257 133924 = true := by
  decide +kernel

private theorem part_44 : entry 320 339 46 8 8 44 961973 1132287 122936 78614 0 2 7 416948 122257 133924 = true := by
  decide +kernel

private theorem chain_36 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 87316 110590 133924 :=
  ChainAt.split (mid:=122257) (ChainAt.cons part_37 (ChainAt.cons part_38 (ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.endAt part_41))))) (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.endAt part_44)))

private theorem part_45 : entry 320 339 46 8 8 44 961973 1132287 122936 89996 85938 0 7 469029 133924 157259 = true := by
  decide +kernel

private theorem part_46 : entry 320 339 46 8 8 44 961973 1132287 122936 85938 83182 2 7 443591 133924 157259 = true := by
  decide +kernel

private theorem part_47 : entry 320 339 46 8 8 44 961973 1132287 122936 83182 0 2 7 425036 133924 157259 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 89996 110590 157259 :=
  ChainAt.split (mid:=133924) (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36))) (ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.endAt part_47)))

private theorem part_48 : entry 320 339 46 8 8 44 961973 1132287 122936 91567 86129 0 7 437144 157259 1000000 = true := by
  decide +kernel

private theorem part_49 : entry 320 339 46 8 8 44 961973 1132287 122936 86129 83995 0 7 394535 157259 1000000 = true := by
  decide +kernel

private theorem part_50 : entry 320 339 46 8 8 44 961973 1132287 122936 83995 0 2 7 375518 157259 1000000 = true := by
  decide +kernel

private theorem chain_49 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 86129 157259 1000000 :=
  ChainAt.cons part_49 (ChainAt.endAt part_50)

private theorem chain_31 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 91567 110590 1000000 :=
  ChainAt.split (mid:=157259) (ChainAt.cons part_32 (chain_33)) (ChainAt.cons part_48 (chain_49))

private theorem chain_4 : ChainAt 320 339 46 8 8 44 961973 1132287 122936 98360 0 1000000 :=
  ChainAt.split (mid:=110590) (ChainAt.cons part_5 (chain_6)) (ChainAt.cons part_29 (ChainAt.cons part_30 (chain_31)))

private theorem covered : Covers 320 339 46 8 8 44 961973 1132287 122936 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (chain_4))))

private theorem checked : verify 320 8 46 44 961973 1132287 122936 20 = true := by
  decide +kernel

theorem closeK8H44B46N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 44 ≤ B.card) (hu : B.card ≤ 46) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 44) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
