module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 320 through 339, with avoiders of sizes 8 to 8 and 10 to 11. -/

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


private theorem part_1 : entry 320 339 11 8 8 10 1060674 1037920 28828 254000 223855 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 320 339 11 8 8 10 1060674 1037920 28828 223855 210784 0 2 949601 0 500000 = true := by
  decide +kernel

private theorem part_3 : entry 320 339 11 8 8 10 1060674 1037920 28828 210784 205236 0 2 921559 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 320 339 11 8 8 10 1060674 1037920 28828 205236 202662 0 2 909394 0 500000 = true := by
  decide +kernel

private theorem part_6 : entry 320 339 11 8 8 10 1060674 1037920 28828 202662 185729 0 2 903694 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 320 339 11 8 8 10 1060674 1037920 28828 185729 177811 0 2 865260 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 320 339 11 8 8 10 1060674 1037920 28828 177811 168167 0 2 846687 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 320 339 11 8 8 10 1060674 1037920 28828 168167 161659 0 2 823498 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 320 339 11 8 8 10 1060674 1037920 28828 161659 157330 0 2 807471 0 250000 = true := by
  decide +kernel

private theorem part_11 : entry 320 339 11 8 8 10 1060674 1037920 28828 157330 154034 0 2 796631 0 250000 = true := by
  decide +kernel

private theorem part_12 : entry 320 339 11 8 8 10 1060674 1037920 28828 154034 152245 0 2 788278 0 250000 = true := by
  decide +kernel

private theorem part_13 : entry 320 339 11 8 8 10 1060674 1037920 28828 152245 150130 0 2 783706 0 250000 = true := by
  decide +kernel

private theorem part_15 : entry 320 339 11 8 8 10 1060674 1037920 28828 150130 136383 0 2 778267 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 320 339 11 8 8 10 1060674 1037920 28828 136383 124553 0 2 741936 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 320 339 11 8 8 10 1060674 1037920 28828 124553 109719 0 2 709176 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 320 339 11 8 8 10 1060674 1037920 28828 109719 93523 0 2 665812 0 125000 = true := by
  decide +kernel

private theorem part_19 : entry 320 339 11 8 8 10 1060674 1037920 28828 93523 80219 0 2 614965 0 125000 = true := by
  decide +kernel

private theorem part_20 : entry 320 339 11 8 8 10 1060674 1037920 28828 80219 71488 0 2 569794 0 125000 = true := by
  decide +kernel

private theorem part_21 : entry 320 339 11 8 8 10 1060674 1037920 28828 71488 66876 0 2 538079 0 125000 = true := by
  decide +kernel

private theorem part_22 : entry 320 339 11 8 8 10 1060674 1037920 28828 66876 64220 0 2 520542 0 125000 = true := by
  decide +kernel

private theorem part_23 : entry 320 339 11 8 8 10 1060674 1037920 28828 64220 62537 0 2 510168 0 125000 = true := by
  decide +kernel

private theorem part_25 : entry 320 339 11 8 8 10 1060674 1037920 28828 62537 56714 0 2 503482 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 320 339 11 8 8 10 1060674 1037920 28828 56714 53777 0 2 479629 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 320 339 11 8 8 10 1060674 1037920 28828 53777 52317 0 2 467132 0 62500 = true := by
  decide +kernel

private theorem part_29 : entry 320 339 11 8 8 10 1060674 1037920 28828 52317 45365 0 3 460793 0 31250 = true := by
  decide +kernel

private theorem part_30 : entry 320 339 11 8 8 10 1060674 1037920 28828 45365 39428 0 3 429316 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 320 339 11 8 8 10 1060674 1037920 28828 39428 34726 0 3 400464 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 320 339 11 8 8 10 1060674 1037920 28828 34726 31122 0 3 376033 0 31250 = true := by
  decide +kernel

private theorem part_33 : entry 320 339 11 8 8 10 1060674 1037920 28828 31122 28586 0 3 356163 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 320 339 11 8 8 10 1060674 1037920 28828 28586 26721 0 3 341482 0 31250 = true := by
  decide +kernel

private theorem part_35 : entry 320 339 11 8 8 10 1060674 1037920 28828 26721 25430 0 3 330266 0 31250 = true := by
  decide +kernel

private theorem part_37 : entry 320 339 11 8 8 10 1060674 1037920 28828 25430 21385 2 3 322270 0 15625 = true := by
  decide +kernel

private theorem part_38 : entry 320 339 11 8 8 10 1060674 1037920 28828 21385 17205 2 3 295807 0 15625 = true := by
  decide +kernel

private theorem part_39 : entry 320 339 11 8 8 10 1060674 1037920 28828 17205 13166 2 3 265670 0 15625 = true := by
  decide +kernel

private theorem part_40 : entry 320 339 11 8 8 10 1060674 1037920 28828 13166 9092 2 3 232821 0 15625 = true := by
  decide +kernel

private theorem part_41 : entry 320 339 11 8 8 10 1060674 1037920 28828 9092 4989 2 3 194038 0 15625 = true := by
  decide +kernel

private theorem part_42 : entry 320 339 11 8 8 10 1060674 1037920 28828 4989 0 2 3 144600 0 15625 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 17205 0 15625 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.endAt part_42)))

private theorem part_43 : entry 320 339 11 8 8 10 1060674 1037920 28828 25430 22696 0 3 284881 15625 31250 = true := by
  decide +kernel

private theorem part_44 : entry 320 339 11 8 8 10 1060674 1037920 28828 22696 20656 0 3 263455 15625 31250 = true := by
  decide +kernel

private theorem part_45 : entry 320 339 11 8 8 10 1060674 1037920 28828 20656 18940 2 3 246156 15625 31250 = true := by
  decide +kernel

private theorem part_46 : entry 320 339 11 8 8 10 1060674 1037920 28828 18940 17091 2 3 230511 15625 31250 = true := by
  decide +kernel

private theorem part_47 : entry 320 339 11 8 8 10 1060674 1037920 28828 17091 15121 2 3 212242 15625 31250 = true := by
  decide +kernel

private theorem part_48 : entry 320 339 11 8 8 10 1060674 1037920 28828 15121 12750 2 3 190651 15625 31250 = true := by
  decide +kernel

private theorem part_49 : entry 320 339 11 8 8 10 1060674 1037920 28828 12750 8786 2 3 160360 15625 31250 = true := by
  decide +kernel

private theorem part_50 : entry 320 339 11 8 8 10 1060674 1037920 28828 8786 1560 2 3 83288 15625 31250 = true := by
  decide +kernel

private theorem chain_51 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 1560 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 1560) < 15625)

private theorem chain_45 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 20656 15625 31250 :=
  ChainAt.cons part_45 (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (chain_51))))))

private theorem chain_36 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 25430 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))) (ChainAt.cons part_43 (ChainAt.cons part_44 (chain_45)))

private theorem chain_29 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 52317 0 31250 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (ChainAt.cons part_33 (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36)))))))

private theorem part_52 : entry 320 339 11 8 8 10 1060674 1037920 28828 52317 46178 0 3 418960 31250 62500 = true := by
  decide +kernel

private theorem part_53 : entry 320 339 11 8 8 10 1060674 1037920 28828 46178 40409 0 3 385567 31250 62500 = true := by
  decide +kernel

private theorem part_54 : entry 320 339 11 8 8 10 1060674 1037920 28828 40409 35509 0 3 350990 31250 62500 = true := by
  decide +kernel

private theorem part_55 : entry 320 339 11 8 8 10 1060674 1037920 28828 35509 31402 0 3 318332 31250 62500 = true := by
  decide +kernel

private theorem part_56 : entry 320 339 11 8 8 10 1060674 1037920 28828 31402 28044 0 3 287734 31250 62500 = true := by
  decide +kernel

private theorem part_57 : entry 320 339 11 8 8 10 1060674 1037920 28828 28044 23818 0 3 259646 31250 62500 = true := by
  decide +kernel

private theorem part_58 : entry 320 339 11 8 8 10 1060674 1037920 28828 23818 19260 0 3 218292 31250 62500 = true := by
  decide +kernel

private theorem part_59 : entry 320 339 11 8 8 10 1060674 1037920 28828 19260 13263 0 3 159150 31250 62500 = true := by
  decide +kernel

private theorem chain_60 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 13263 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13263) < 31250)

private theorem chain_52 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 52317 31250 62500 :=
  ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (chain_60))))))))

private theorem chain_28 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 52317 0 62500 :=
  ChainAt.split (mid:=31250) (chain_29) (chain_52)

private theorem part_61 : entry 320 339 11 8 8 10 1060674 1037920 28828 62537 55655 0 2 425076 62500 125000 = true := by
  decide +kernel

private theorem part_62 : entry 320 339 11 8 8 10 1060674 1037920 28828 55655 49448 0 3 384466 62500 125000 = true := by
  decide +kernel

private theorem part_63 : entry 320 339 11 8 8 10 1060674 1037920 28828 49448 41113 0 3 342779 62500 125000 = true := by
  decide +kernel

private theorem part_64 : entry 320 339 11 8 8 10 1060674 1037920 28828 41113 30923 0 3 274061 62500 125000 = true := by
  decide +kernel

private theorem part_65 : entry 320 339 11 8 8 10 1060674 1037920 28828 30923 17619 0 3 116808 62500 125000 = true := by
  decide +kernel

private theorem chain_66 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 17619 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17619) < 62500)

private theorem chain_65 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 30923 62500 125000 :=
  ChainAt.cons part_65 (chain_66)

private theorem chain_24 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 62537 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28)))) (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (chain_65)))))

private theorem chain_19 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 93523 0 125000 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (chain_24)))))

private theorem part_67 : entry 320 339 11 8 8 10 1060674 1037920 28828 150130 124259 0 2 733434 125000 250000 = true := by
  decide +kernel

private theorem part_68 : entry 320 339 11 8 8 10 1060674 1037920 28828 124259 99691 0 2 640839 125000 250000 = true := by
  decide +kernel

private theorem part_69 : entry 320 339 11 8 8 10 1060674 1037920 28828 99691 78730 0 2 533784 125000 250000 = true := by
  decide +kernel

private theorem part_70 : entry 320 339 11 8 8 10 1060674 1037920 28828 78730 61801 0 2 412139 125000 250000 = true := by
  decide +kernel

private theorem part_71 : entry 320 339 11 8 8 10 1060674 1037920 28828 61801 39561 0 3 241600 125000 250000 = true := by
  decide +kernel

private theorem chain_72 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 39561 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 39561) < 125000)

private theorem chain_71 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 61801 125000 250000 :=
  ChainAt.cons part_71 (chain_72)

private theorem chain_14 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 150130 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))))) (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (chain_71)))))

private theorem chain_9 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 168167 0 250000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (chain_14)))))

private theorem part_73 : entry 320 339 11 8 8 10 1060674 1037920 28828 202662 174948 0 2 864193 250000 500000 = true := by
  decide +kernel

private theorem part_74 : entry 320 339 11 8 8 10 1060674 1037920 28828 174948 146616 0 2 765479 250000 500000 = true := by
  decide +kernel

private theorem part_75 : entry 320 339 11 8 8 10 1060674 1037920 28828 146616 109371 0 2 639293 250000 500000 = true := by
  decide +kernel

private theorem chain_76 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 109371 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 109371) < 250000)

private theorem chain_5 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 202662 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))) (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (chain_76))))

private theorem part_77 : entry 320 339 11 8 8 10 1060674 1037920 28828 254000 197739 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_78 : entry 320 339 11 8 8 10 1060674 1037920 28828 197739 136897 0 2 705710 500000 1000000 = true := by
  decide +kernel

private theorem chain_79 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 136897 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 136897) < 500000)

private theorem chain_0 : ChainAt 320 339 11 8 8 10 1060674 1037920 28828 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5))))) (ChainAt.cons part_77 (ChainAt.cons part_78 (chain_79)))

private theorem covered : Covers 320 339 11 8 8 10 1060674 1037920 28828 :=
  chain_0

private theorem checked : verify 320 8 11 10 1060674 1037920 28828 20 = true := by
  decide +kernel

theorem closeK8H10B11N320M339 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 320 ≤ n) (hm : n ≤ 339) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 10 ≤ B.card) (hu : B.card ≤ 11) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 320) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 10) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
