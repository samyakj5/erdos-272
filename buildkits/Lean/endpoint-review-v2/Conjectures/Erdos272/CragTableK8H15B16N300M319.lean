module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 8 to 8 and 15 to 16. -/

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


private theorem part_0 : entry 300 319 16 8 8 15 1042670 1130291 45528 254000 189837 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 16 8 8 15 1042670 1130291 45528 189837 146524 0 2 874740 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 16 8 8 15 1042670 1130291 45528 146524 115120 0 2 768904 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 16 8 8 15 1042670 1130291 45528 115120 89178 0 2 681921 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 16 8 8 15 1042670 1130291 45528 89178 72664 0 3 600588 0 1000000 = true := by
  decide +kernel

private theorem part_5 : entry 300 319 16 8 8 15 1042670 1130291 45528 72664 62090 0 3 542460 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 16 8 8 15 1042670 1130291 45528 62090 55452 0 3 501692 0 1000000 = true := by
  decide +kernel

private theorem part_7 : entry 300 319 16 8 8 15 1042670 1130291 45528 55452 51718 0 3 474299 0 1000000 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 16 8 8 15 1042670 1130291 45528 51718 48559 0 4 458166 0 1000000 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 16 8 8 15 1042670 1130291 45528 48559 46434 0 4 444057 0 1000000 = true := by
  decide +kernel

private theorem part_10 : entry 300 319 16 8 8 15 1042670 1130291 45528 46434 44965 0 4 434305 0 1000000 = true := by
  decide +kernel

private theorem part_12 : entry 300 319 16 8 8 15 1042670 1130291 45528 44965 38270 0 4 427434 0 47192 = true := by
  decide +kernel

private theorem part_13 : entry 300 319 16 8 8 15 1042670 1130291 45528 38270 34965 0 4 394589 0 47192 = true := by
  decide +kernel

private theorem part_14 : entry 300 319 16 8 8 15 1042670 1130291 45528 34965 33198 0 4 377313 0 47192 = true := by
  decide +kernel

private theorem part_15 : entry 300 319 16 8 8 15 1042670 1130291 45528 33198 31973 2 4 367741 0 47192 = true := by
  decide +kernel

private theorem part_17 : entry 300 319 16 8 8 15 1042670 1130291 45528 31973 25300 2 4 360954 0 23596 = true := by
  decide +kernel

private theorem part_18 : entry 300 319 16 8 8 15 1042670 1130291 45528 25300 19388 2 4 321454 0 23596 = true := by
  decide +kernel

private theorem part_19 : entry 300 319 16 8 8 15 1042670 1130291 45528 19388 14158 2 5 281816 0 23596 = true := by
  decide +kernel

private theorem part_20 : entry 300 319 16 8 8 15 1042670 1130291 45528 14158 9297 2 5 241309 0 23596 = true := by
  decide +kernel

private theorem part_21 : entry 300 319 16 8 8 15 1042670 1130291 45528 9297 3547 2 5 196176 0 23596 = true := by
  decide +kernel

private theorem part_22 : entry 300 319 16 8 8 15 1042670 1130291 45528 3547 0 2 5 122448 0 23596 = true := by
  decide +kernel

private theorem chain_19 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 19388 0 23596 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.endAt part_22)))

private theorem part_23 : entry 300 319 16 8 8 15 1042670 1130291 45528 31973 28331 2 4 311986 23596 47192 = true := by
  decide +kernel

private theorem part_24 : entry 300 319 16 8 8 15 1042670 1130291 45528 28331 24926 2 4 285172 23596 47192 = true := by
  decide +kernel

private theorem part_25 : entry 300 319 16 8 8 15 1042670 1130291 45528 24926 21768 2 4 257297 23596 47192 = true := by
  decide +kernel

private theorem part_26 : entry 300 319 16 8 8 15 1042670 1130291 45528 21768 17785 2 5 228019 23596 47192 = true := by
  decide +kernel

private theorem part_27 : entry 300 319 16 8 8 15 1042670 1130291 45528 17785 11575 2 5 183470 23596 47192 = true := by
  decide +kernel

private theorem chain_28 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 11575 23596 47192 :=
  ChainAt.close (by decide +kernel : min 47192 (Maple.exteriorCost 11575) < 23596)

private theorem chain_25 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 24926 23596 47192 :=
  ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28)))

private theorem chain_16 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 31973 0 47192 :=
  ChainAt.split (mid:=23596) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))) (ChainAt.cons part_23 (ChainAt.cons part_24 (chain_25)))

private theorem part_29 : entry 300 319 16 8 8 15 1042670 1130291 45528 44965 37352 0 4 346674 47192 1000000 = true := by
  decide +kernel

private theorem part_30 : entry 300 319 16 8 8 15 1042670 1130291 45528 37352 30165 0 4 289798 47192 1000000 = true := by
  decide +kernel

private theorem part_31 : entry 300 319 16 8 8 15 1042670 1130291 45528 30165 23538 0 5 219355 47192 1000000 = true := by
  decide +kernel

private theorem part_32 : entry 300 319 16 8 8 15 1042670 1130291 45528 23538 11132 2 5 95193 47192 1000000 = true := by
  decide +kernel

private theorem chain_33 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 11132 47192 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 11132) < 47192)

private theorem chain_11 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 44965 0 1000000 :=
  ChainAt.split (mid:=47192) (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16))))) (ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))))

private theorem chain_9 : ChainAt 300 319 16 8 8 15 1042670 1130291 45528 48559 0 1000000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (chain_11))

private theorem covered : Covers 300 319 16 8 8 15 1042670 1130291 45528 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))))))

private theorem checked : verify 300 8 16 15 1042670 1130291 45528 20 = true := by
  decide +kernel

theorem closeK8H15B16N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 15 ≤ B.card) (hu : B.card ≤ 16) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 15) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
