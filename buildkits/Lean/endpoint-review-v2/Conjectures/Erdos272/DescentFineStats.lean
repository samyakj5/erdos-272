module

public import Conjectures.Erdos272.DescentFine

/-! Prime counts and reciprocal sums used to price the mixed steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid.Refined

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats1 : Check 999 220 168 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats2 : Check 499 210 95 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats3 : Check 333 203 67 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats4 : Check 249 198 53 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats5 : Check 199 195 46 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats6 : Check 166 191 38 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats7 : Check 142 188 34 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats8 : Check 124 185 30 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem stats10 : Check 99 181 25 := by decide +kernel

end ReserveGrid.Refined
end
end Conjectures.Erdos272
