module

public import Conjectures.Erdos272.DescentArmPrices

/-! Numerically verified fixed-pair bounds on boards of at most 499. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
variable {n t : ℕ}

def base499 : ℕ → ℕ
  | 2 => 10
  | 3 => 22
  | 4 => 37
  | 5 => 50
  | 6 => 70
  | 7 => 84
  | 8 => 98
  | _ => 0

def excess499 : ℕ → ℕ
  | 2 => 50
  | 3 => 98
  | 4 => 136
  | 5 => 214
  | 6 => 298
  | 7 => 290
  | 8 => 394
  | _ => 0

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000

private theorem fee499_2 : 2*excess 499 2 10 0 499 ≤ 50 := by decide +kernel

private theorem fee499_3 : 2*excess 499 3 22 0 499 ≤ 98 := by decide +kernel

private theorem fee499_4 : 2*excess 499 4 37 0 499 ≤ 136 := by decide +kernel

private theorem fee499_5 : 2*excess 499 5 50 0 499 ≤ 214 := by decide +kernel

private theorem fee499_6 : 2*excess 499 6 70 0 499 ≤ 298 := by decide +kernel

private theorem fee499_7 : 2*excess 499 7 84 0 499 ≤ 290 := by decide +kernel

private theorem fee499_8 : 2*excess 499 8 98 0 499 ≤ 394 := by decide +kernel

theorem discount499 (hM : n ≤ 499) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base499 t) (excess499 t) := by
  interval_cases t
  · change Discount n 2 10 50
    exact discount_of_excess hM fee499_2
  · change Discount n 3 22 98
    exact discount_of_excess hM fee499_3
  · change Discount n 4 37 136
    exact discount_of_excess hM fee499_4
  · change Discount n 5 50 214
    exact discount_of_excess hM fee499_5
  · change Discount n 6 70 298
    exact discount_of_excess hM fee499_6
  · change Discount n 7 84 290
    exact discount_of_excess hM fee499_7
  · change Discount n 8 98 394
    exact discount_of_excess hM fee499_8
end PairRay.DescentArm
end
end Conjectures.Erdos272
