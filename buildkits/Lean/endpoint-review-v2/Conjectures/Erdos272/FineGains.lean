module

public import Conjectures.Erdos272.ReduceRegular24

/-! Nonordinary regular capacities in the short board ranges. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint

set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

theorem gain176017 : checkGains 17 48708 1760 40 = true := by decide +kernel

theorem gain176021 : checkGains 21 58768 1760 40 = true := by decide +kernel

theorem gain176024 : checkGains 24 65733 1760 40 = true := by decide +kernel

theorem gain176026 : checkGains 26 70072 1760 40 = true := by decide +kernel

theorem gain176027 : checkGains 27 72147 1760 10 = true := by decide +kernel

theorem gain176028 : checkGains 28 74147 1760 20 = true := by decide +kernel

theorem gain176030 : checkGains 30 77959 1760 40 = true := by decide +kernel

theorem gain177027 : checkGains 27 72368 1770 10 = true := by decide +kernel

theorem gain178027 : checkGains 27 72749 1780 20 = true := by decide +kernel

theorem gain178028 : checkGains 28 74757 1780 20 = true := by decide +kernel

end WorstPoint
end
end Conjectures.Erdos272

