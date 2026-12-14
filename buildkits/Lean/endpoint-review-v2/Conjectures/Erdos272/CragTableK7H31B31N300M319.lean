module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 7 to 7 and 31 to 31. -/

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


private theorem part_0 : entry 300 319 31 7 7 31 994586 1163547 88865 254000 136062 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 31 7 7 31 994586 1163547 88865 136062 86801 0 3 741066 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 31 7 7 31 994586 1163547 88865 86801 66367 0 5 592575 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 31 7 7 31 994586 1163547 88865 66367 60142 0 5 518570 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 31 7 7 31 994586 1163547 88865 60142 58367 0 5 493812 0 1000000 = true := by
  decide +kernel

private theorem part_6 : entry 300 319 31 7 7 31 994586 1163547 88865 58367 54825 0 5 486520 0 62241 = true := by
  decide +kernel

private theorem part_8 : entry 300 319 31 7 7 31 994586 1163547 88865 54825 0 0 6 471629 0 31120 = true := by
  decide +kernel

private theorem part_9 : entry 300 319 31 7 7 31 994586 1163547 88865 54825 0 0 5 431982 31120 62241 = true := by
  decide +kernel

private theorem chain_7 : ChainAt 300 319 31 7 7 31 994586 1163547 88865 54825 0 62241 :=
  ChainAt.split (mid:=31120) (ChainAt.endAt part_8) (ChainAt.endAt part_9)

private theorem part_10 : entry 300 319 31 7 7 31 994586 1163547 88865 58367 54319 0 6 401522 62241 1000000 = true := by
  decide +kernel

private theorem part_11 : entry 300 319 31 7 7 31 994586 1163547 88865 54319 0 0 6 376490 62241 1000000 = true := by
  decide +kernel

private theorem chain_5 : ChainAt 300 319 31 7 7 31 994586 1163547 88865 58367 0 1000000 :=
  ChainAt.split (mid:=62241) (ChainAt.cons part_6 (chain_7)) (ChainAt.cons part_10 (ChainAt.endAt part_11))

private theorem covered : Covers 300 319 31 7 7 31 994586 1163547 88865 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.cons part_4 (chain_5)))))

private theorem checked : verify 300 7 31 31 994586 1163547 88865 20 = true := by
  decide +kernel

theorem closeK7H31B31N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 7 ≤ Y.card)
    (hy : Y.card ≤ 7) (hb : 31 ≤ B.card) (hu : B.card ≤ 31) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 7) hk hy
    (by decide : 7 < 31) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
