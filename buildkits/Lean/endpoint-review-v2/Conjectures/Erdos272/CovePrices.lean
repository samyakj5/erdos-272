module

public import Conjectures.Erdos272.HitApply

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.HitCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000


theorem coveFeeBoth900k2 : hitToll ⟨900, 999, 8, 5, 1041, 82200, false⟩ 3 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k2 : hitToll ⟨900, 999, 8, 5, 7303, 83500, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k19 : hitToll ⟨900, 999, 8, 5, 8159, 83500, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k22 : hitToll ⟨900, 999, 8, 5, 8546, 83500, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k24 : hitToll ⟨900, 999, 8, 5, 8677, 83500, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k25 : hitToll ⟨900, 999, 8, 5, 8962, 83500, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k26 : hitToll ⟨900, 955, 8, 5, 8896, 83500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo956k26 : hitToll ⟨956, 999, 8, 5, 8331, 83500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k27 : hitToll ⟨900, 979, 8, 5, 9193, 83500, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo980k27 : hitToll ⟨980, 999, 8, 5, 8268, 83500, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k28 : hitToll ⟨900, 955, 8, 5, 9398, 83500, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo956k28 : hitToll ⟨956, 999, 8, 5, 8806, 83500, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k30 : hitToll ⟨900, 979, 8, 5, 9911, 83500, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo980k30 : hitToll ⟨980, 999, 8, 5, 8924, 83500, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k33 : hitToll ⟨900, 999, 8, 5, 10483, 83500, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k37 : hitToll ⟨900, 999, 8, 5, 11439, 83500, true⟩ 44 := by
  unfold hitToll
  decide +kernel

theorem coveFeeSolo900k45 : hitToll ⟨900, 999, 8, 5, 12162, 83500, true⟩ 51 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272
