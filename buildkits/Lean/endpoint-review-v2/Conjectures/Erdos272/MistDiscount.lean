module

public import Conjectures.Erdos272.DescentArmPrices

/-! Numerically verified fixed-pair bounds on boards of at most 449. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
variable {n t : ℕ}

def base449 : ℕ → ℕ
  | 2 => 10
  | 3 => 23
  | 4 => 38
  | 5 => 49
  | 6 => 70
  | 7 => 83
  | 8 => 102
  | _ => 0

def excess449 : ℕ → ℕ
  | 2 => 30
  | 3 => 64
  | 4 => 86
  | 5 => 178
  | 6 => 224
  | 7 => 228
  | 8 => 248
  | _ => 0

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000

private theorem fee449_2 : 2*excess 449 2 10 0 449 ≤ 30 := by decide +kernel

private theorem fee449_3 : 2*excess 449 3 23 0 449 ≤ 64 := by decide +kernel

private theorem fee449_4 : 2*excess 449 4 38 0 449 ≤ 86 := by decide +kernel

private theorem fee449_5 : 2*excess 449 5 49 0 449 ≤ 178 := by decide +kernel

private theorem fee449_6 : 2*excess 449 6 70 0 449 ≤ 224 := by decide +kernel

private theorem fee449_7 : 2*excess 449 7 83 0 449 ≤ 228 := by decide +kernel

private theorem fee449_8 : 2*excess 449 8 102 0 449 ≤ 248 := by decide +kernel

theorem discount449 (hM : n ≤ 449) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base449 t) (excess449 t) := by
  interval_cases t
  · change Discount n 2 10 30
    exact discount_of_excess hM fee449_2
  · change Discount n 3 23 64
    exact discount_of_excess hM fee449_3
  · change Discount n 4 38 86
    exact discount_of_excess hM fee449_4
  · change Discount n 5 49 178
    exact discount_of_excess hM fee449_5
  · change Discount n 6 70 224
    exact discount_of_excess hM fee449_6
  · change Discount n 7 83 228
    exact discount_of_excess hM fee449_7
  · change Discount n 8 102 248
    exact discount_of_excess hM fee449_8
end PairRay.DescentArm

end
end Conjectures.Erdos272
