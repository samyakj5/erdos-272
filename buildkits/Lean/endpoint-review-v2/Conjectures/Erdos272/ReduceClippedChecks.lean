module

public import Conjectures.Erdos272.ReduceClippedTree

/-! Kernel checks for boards from 2,200 to 5,000 and clipped fringes up to eight. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace ClipCalc

variable {L K j i k w A C m V W : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked2600 : walk 2600 76 9 14 2 1 1 [] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked5000 : walk 5000 88 9 14 2 1 1 [] = true := by decide +kernel

theorem fee2200 (hn : 2200 ≤ n) (hu : n ≤ 5000) (hg : g ≤ n) (ht : t ≤ 8) :
    1000*clippedFee t (n-g) g ≤ 35*t*n := by
  by_cases h : n ≤ 2600
  · have hv := checked_bound checked2600 hg h (show t < 9 by omega)
    linarith only [hv,Nat.mul_le_mul_left t hn,Nat.zero_le t]
  have hv := checked_bound checked5000 hg hu (show t < 9 by omega)
  linarith only [hv,Nat.mul_le_mul_left t (by omega : 2600 ≤ n),Nat.zero_le t]


end ClipCalc

end PairRay


end
end Conjectures.Erdos272
