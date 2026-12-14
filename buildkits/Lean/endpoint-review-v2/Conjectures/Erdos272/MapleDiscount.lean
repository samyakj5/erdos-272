module

public import Conjectures.Erdos272.DescentArmPrices

/-! Numerically verified fixed-pair bounds on boards of at most 899. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
variable {n t : ℕ}

def base899 : ℕ → ℕ
  | 2 => 14
  | 3 => 28
  | 4 => 46
  | 5 => 62
  | 6 => 87
  | 7 => 104
  | 8 => 129
  | _ => 0

def excess899 : ℕ → ℕ
  | 2 => 16
  | 3 => 120
  | 4 => 180
  | 5 => 336
  | 6 => 456
  | 7 => 514
  | 8 => 592
  | _ => 0

set_option maxRecDepth 35000
set_option maxHeartbeats 80000000

private theorem fee899_2 : 2*excess 899 2 14 0 899 ≤ 16 := by decide +kernel

private theorem fee899_3 : 2*excess 899 3 28 0 899 ≤ 120 := by decide +kernel

private theorem fee899_4 : 2*excess 899 4 46 0 899 ≤ 180 := by decide +kernel

private theorem fee899_5 : 2*excess 899 5 62 0 899 ≤ 336 := by decide +kernel

private theorem fee899_6 : 2*excess 899 6 87 0 899 ≤ 456 := by decide +kernel

private theorem fee899_7 : 2*excess 899 7 104 0 899 ≤ 514 := by decide +kernel

private theorem fee899_8 : 2*excess 899 8 129 0 899 ≤ 592 := by decide +kernel

theorem discount899 (hM : n ≤ 899) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base899 t) (excess899 t) := by
  interval_cases t
  · change Discount n 2 14 16
    exact discount_of_excess hM fee899_2
  · change Discount n 3 28 120
    exact discount_of_excess hM fee899_3
  · change Discount n 4 46 180
    exact discount_of_excess hM fee899_4
  · change Discount n 5 62 336
    exact discount_of_excess hM fee899_5
  · change Discount n 6 87 456
    exact discount_of_excess hM fee899_6
  · change Discount n 7 104 514
    exact discount_of_excess hM fee899_7
  · change Discount n 8 129 592
    exact discount_of_excess hM fee899_8
end PairRay.DescentArm
end
end Conjectures.Erdos272
