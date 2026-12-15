module

public import LeanNext.LargeHeightFast

/-! Proposition lg:high of paper/tex/large.tex, boards 280 through 289. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightFast280
open StarIntervalTable (scan)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

theorem checked : scan (fun i => LargeHeightFast.row (280+i)) 10 = true := by decide +kernel

end Conjectures.Erdos272.Middle.LargeHeightFast280
