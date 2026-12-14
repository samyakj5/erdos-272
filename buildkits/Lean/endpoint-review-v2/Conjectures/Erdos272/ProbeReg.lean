module

public import Conjectures.Erdos272.MillRegularShort

/-! Exact regular count in the lower band. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem probe_regular_check : checkGains 3 0 1500 260 = true := by decide +kernel

variable {c : ℤ}

theorem Witness.regular1500 (w : Witness F n c B) (hn : 1500 ≤ n) (hu : n ≤ 1759) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1656*n^2 := by
  have hs := w.bare_mill_cap
  have hv := gain_sound probe_regular_check hn (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272

