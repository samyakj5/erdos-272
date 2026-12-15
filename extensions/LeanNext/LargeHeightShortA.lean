module

public import LeanNext.LargeHeightShortTable

/-!
Proposition lg:high in paper/tex/large.tex.
First ten boards of the two-rate comparison with short regular charges.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightShortA
open LargeHeightShortTable (row)
open StarIntervalTable (scan)

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem first : scan (fun i => row (100+i)) 10 = true := by decide +kernel

end Conjectures.Erdos272.Middle.LargeHeightShortA
