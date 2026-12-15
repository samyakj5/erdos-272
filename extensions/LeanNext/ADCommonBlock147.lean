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

-- Approximate comparison count 6992

theorem band98_31_44 : ADCommon.part 98 chart98.grid 31 44 23 = true := by
  decide +kernel

theorem same98_31 : StarIntervalTable.withinRow 98 chart98.grid 31 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
