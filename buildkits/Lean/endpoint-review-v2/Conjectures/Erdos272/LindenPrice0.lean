module

public import Conjectures.Erdos272.MangroveCell

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.CoveCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem feeLinden6b6n400k13 : exactWidth 6 400 57005 13 50 = true := by decide +kernel

theorem priceLinden6b6n400k13 : hitToll ⟨400, 449, 13, 7, 13491, 89505, true⟩ 13 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b6n400k14 : exactWidth 6 400 54604 14 50 = true := by decide +kernel

theorem priceLinden6b6n400k14 : hitToll ⟨400, 449, 14, 7, 13940, 89604, true⟩ 14 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k15 : exactWidth 6 400 52210 15 50 = true := by decide +kernel

theorem priceLinden6b7n400k15 : hitToll ⟨400, 449, 15, 8, 14853, 89710, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k16 : exactWidth 6 400 49822 16 50 = true := by decide +kernel

theorem priceLinden6b7n400k16 : hitToll ⟨400, 449, 16, 8, 15210, 89822, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k17 : exactWidth 6 400 47440 17 50 = true := by decide +kernel

theorem priceLinden6b7n400k17 : hitToll ⟨400, 449, 17, 8, 15890, 89940, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k18 : exactWidth 6 400 45065 18 50 = true := by decide +kernel

theorem priceLinden6b7n400k18 : hitToll ⟨400, 449, 18, 8, 16258, 90065, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k19 : exactWidth 6 400 42695 19 50 = true := by decide +kernel

theorem priceLinden6b7n400k19 : hitToll ⟨400, 449, 19, 8, 17028, 90195, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeLinden6b7n400k20 : exactWidth 6 400 40332 20 50 = true := by decide +kernel

theorem priceLinden6b7n400k20 : hitToll ⟨400, 449, 20, 8, 17394, 90332, true⟩ 20 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272
