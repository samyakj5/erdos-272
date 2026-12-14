module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 319, with avoiders of sizes 6 to 6 and 27 to 32. -/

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


private theorem part_0 : entry 300 319 32 6 6 27 989070 1144680 91675 254000 132548 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem part_1 : entry 300 319 32 6 6 27 989070 1144680 91675 132548 85891 0 3 731477 0 1000000 = true := by
  decide +kernel

private theorem part_2 : entry 300 319 32 6 6 27 989070 1144680 91675 85891 66565 0 3 589478 0 1000000 = true := by
  decide +kernel

private theorem part_3 : entry 300 319 32 6 6 27 989070 1144680 91675 66565 59423 0 4 519338 0 1000000 = true := by
  decide +kernel

private theorem part_4 : entry 300 319 32 6 6 27 989070 1144680 91675 59423 0 0 4 490871 0 1000000 = true := by
  decide +kernel

private theorem covered : Covers 300 319 32 6 6 27 989070 1144680 91675 :=
  ChainAt.cons part_0 (ChainAt.cons part_1 (ChainAt.cons part_2 (ChainAt.cons part_3 (ChainAt.endAt part_4))))

private theorem checked : verify 300 6 32 27 989070 1144680 91675 20 = true := by
  decide +kernel

theorem closeK6H27B32N300M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 319) (hk : 6 ≤ Y.card)
    (hy : Y.card ≤ 6) (hb : 27 ≤ B.card) (hu : B.card ≤ 32) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 6) hk hy
    (by decide : 6 < 27) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
