module

public import Conjectures.Erdos272.DescentExcess

/-! The sum of fees above 221 for clipping level 7 on boards of at most 1499. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent

set_option maxRecDepth 35000 in
set_option maxHeartbeats 80000000 in
theorem price1499_7 : 2*excess 1499 7 221 0 1499 ≤ 522 := by decide +kernel

end PairRay.Descent
end
end Conjectures.Erdos272
