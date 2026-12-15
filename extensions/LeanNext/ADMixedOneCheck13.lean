module

public import LeanNext.ADMixedOneTable

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMixedOne
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open StarIntervalTable (scan scan_sound scan_block)
open scoped BigOperators Classical
noncomputable section

variable {n m d l r a b v L R : ℕ} {α p q β c : ℤ} {F : Family} {W : Block} {B : Finset ℕ}

set_option maxRecDepth 24000
set_option maxHeartbeats 40000000

theorem r13 : rows 13 1 = true := by decide +kernel
theorem r36 : rows 36 2 = true := by decide +kernel
theorem r94 : rows 94 19 = true := by decide +kernel

end
end Conjectures.Erdos272.Middle.ADMixedOne
