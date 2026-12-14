module

public import Conjectures.Erdos272.DescentArmPrices

/-! Numerically verified fixed-pair bounds on boards of at most 631. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
variable {n t : ℕ}

def base631 : ℕ → ℕ
  | 2 => 14
  | 3 => 26
  | 4 => 43
  | 5 => 58
  | 6 => 82
  | 7 => 97
  | 8 => 116
  | _ => 0

def excess631 : ℕ → ℕ
  | 2 => 12
  | 3 => 88
  | 4 => 120
  | 5 => 234
  | 6 => 306
  | 7 => 330
  | 8 => 414
  | _ => 0

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000

private theorem fee631_2 : 2*excess 631 2 14 0 631 ≤ 12 := by decide +kernel

private theorem fee631_3 : 2*excess 631 3 26 0 631 ≤ 88 := by decide +kernel

private theorem fee631_4 : 2*excess 631 4 43 0 631 ≤ 120 := by decide +kernel

private theorem fee631_5 : 2*excess 631 5 58 0 631 ≤ 234 := by decide +kernel

private theorem fee631_6 : 2*excess 631 6 82 0 631 ≤ 306 := by decide +kernel

private theorem fee631_7 : 2*excess 631 7 97 0 631 ≤ 330 := by decide +kernel

private theorem fee631_8 : 2*excess 631 8 116 0 631 ≤ 414 := by decide +kernel

theorem discount631 (hM : n ≤ 631) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base631 t) (excess631 t) := by
  interval_cases t
  · change Discount n 2 14 12
    exact discount_of_excess hM fee631_2
  · change Discount n 3 26 88
    exact discount_of_excess hM fee631_3
  · change Discount n 4 43 120
    exact discount_of_excess hM fee631_4
  · change Discount n 5 58 234
    exact discount_of_excess hM fee631_5
  · change Discount n 6 82 306
    exact discount_of_excess hM fee631_6
  · change Discount n 7 97 330
    exact discount_of_excess hM fee631_7
  · change Discount n 8 116 414
    exact discount_of_excess hM fee631_8
end PairRay.DescentArm
end
end Conjectures.Erdos272
