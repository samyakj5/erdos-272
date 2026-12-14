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

theorem gain180017 : checkGains 17 48500 1800 200 = true := by decide +kernel

theorem gain180021 : checkGains 21 58500 1800 200 = true := by decide +kernel

theorem gain180030 : checkGains 30 77500 1800 200 = true := by decide +kernel

theorem gain180024 : checkGains 24 65500 1800 50 = true := by decide +kernel

theorem gain180027 : checkGains 27 72000 1800 50 = true := by decide +kernel

theorem gain180028 : checkGains 28 74100 1800 50 = true := by decide +kernel

theorem gain185024 : checkGains 24 66500 1850 50 = true := by decide +kernel

theorem gain185027 : checkGains 27 73200 1850 50 = true := by decide +kernel

theorem gain190024 : checkGains 24 67200 1900 100 = true := by decide +kernel

theorem gain190027 : checkGains 27 73800 1900 100 = true := by decide +kernel

end WorstPoint

end
end Conjectures.Erdos272
