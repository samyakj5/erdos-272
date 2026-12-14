module

public import Conjectures.Erdos272.DescentExcess

/-! The sum of fees above 80 for clipping level 3 on boards of at most 1499. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent

set_option maxRecDepth 35000 in
set_option maxHeartbeats 80000000 in
theorem price1499_3 : 2*excess 1499 3 80 0 1499 ≤ 54 := by decide +kernel

end PairRay.Descent
end
end Conjectures.Erdos272
