module

public import Conjectures.Erdos272.DescentArmPrices

/-! Numerically verified fixed-pair bounds on boards of at most 399. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
variable {n t : ℕ}

def base399 : ℕ → ℕ
  | 2 => 8
  | 3 => 22
  | 4 => 35
  | 5 => 47
  | 6 => 66
  | 7 => 80
  | 8 => 96
  | _ => 0

def excess399 : ℕ → ℕ
  | 2 => 52
  | 3 => 60
  | 4 => 92
  | 5 => 164
  | 6 => 218
  | 7 => 188
  | 8 => 228
  | _ => 0

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000

private theorem fee399_2 : 2*excess 399 2 8 0 399 ≤ 52 := by decide +kernel

private theorem fee399_3 : 2*excess 399 3 22 0 399 ≤ 60 := by decide +kernel

private theorem fee399_4 : 2*excess 399 4 35 0 399 ≤ 92 := by decide +kernel

private theorem fee399_5 : 2*excess 399 5 47 0 399 ≤ 164 := by decide +kernel

private theorem fee399_6 : 2*excess 399 6 66 0 399 ≤ 218 := by decide +kernel

private theorem fee399_7 : 2*excess 399 7 80 0 399 ≤ 188 := by decide +kernel

private theorem fee399_8 : 2*excess 399 8 96 0 399 ≤ 228 := by decide +kernel

theorem discount399 (hM : n ≤ 399) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base399 t) (excess399 t) := by
  interval_cases t
  · change Discount n 2 8 52
    exact discount_of_excess hM fee399_2
  · change Discount n 3 22 60
    exact discount_of_excess hM fee399_3
  · change Discount n 4 35 92
    exact discount_of_excess hM fee399_4
  · change Discount n 5 47 164
    exact discount_of_excess hM fee399_5
  · change Discount n 6 66 218
    exact discount_of_excess hM fee399_6
  · change Discount n 7 80 188
    exact discount_of_excess hM fee399_7
  · change Discount n 8 96 228
    exact discount_of_excess hM fee399_8
end PairRay.DescentArm

end
end Conjectures.Erdos272
