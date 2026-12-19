module

public import LeanNext.LargeHeightFast

/-!
Proposition lg:high in paper/tex/large.tex.
Use the same row comparisons as on boards 110 through 299, via row_eq.
The statement of LargeHeightShortA.first is unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightShortA
open LargeHeightShortTable (row)
open StarIntervalTable (scan)

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

theorem first : scan (fun i => row (100+i)) 10 = true := by
  have same : (fun i => row (100+i)) = (fun i => LargeHeightFast.row (100+i)) :=
    funext fun i => (LargeHeightFast.row_eq (100+i)).symm
  have checked : scan (fun i => LargeHeightFast.row (100+i)) 10 = true := by decide +kernel
  exact (congrArg (fun f => scan f 10) same).trans checked

end Conjectures.Erdos272.Middle.LargeHeightShortA
