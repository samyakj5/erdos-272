module

public import Conjectures.Erdos272.DescentArmExcess

/-! The sum of fees above 122 for clipping level 7 on boards of at most 1319. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm

set_option maxRecDepth 35000 in
set_option maxHeartbeats 80000000 in
theorem price1319_7 : 2*excess 1319 7 122 0 1319 ≤ 588 := by decide +kernel

end PairRay.DescentArm
end
end Conjectures.Erdos272
