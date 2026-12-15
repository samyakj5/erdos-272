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

-- Approximate comparison count 23974

theorem band98_25_26 : ADCommon.part 98 chart98.grid 25 26 47 = true := by
  decide +kernel

theorem same98_25 : StarIntervalTable.withinRow 98 chart98.grid 25 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
