module

public import Conjectures.Erdos272.ReduceRegular24

/-! Exact capacity savings for four ranges of the second witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

theorem mill18 : checkGains 18 53000 2000 200 = true := by decide +kernel

theorem mill24 : checkGains 24 68000 2000 200 = true := by decide +kernel

theorem mill27 : checkGains 27 74500 2000 200 = true := by decide +kernel

theorem mill30 : checkGains 30 81000 2000 200 = true := by decide +kernel

end WorstPoint

end
end Conjectures.Erdos272
