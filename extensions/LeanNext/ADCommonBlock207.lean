module

public import LeanNext.ADCommonEntries

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Kernel checks for the packed entries. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace Conjectures.Erdos272.Middle.ADCommonData
open StarIntervalTable (scan scan_block)
noncomputable section

-- Approximate comparison count 10276

theorem pair98_68 : scan (fun k => ADNarrow.line chart98 98 (68+k)) 30 = true := by
  decide +kernel

theorem flat98 : ADCommonPrice.flat chart98 98 6540 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
