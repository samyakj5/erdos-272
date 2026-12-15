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

-- Approximate comparison count 12679

theorem band98_40_21 : ADCommon.part 98 chart98.grid 40 21 37 = true := by
  decide +kernel

theorem same98_40 : StarIntervalTable.withinRow 98 chart98.grid 40 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
