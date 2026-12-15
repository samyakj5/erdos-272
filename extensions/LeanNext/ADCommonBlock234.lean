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

-- Approximate comparison count 17203

theorem price32_29 : ADCommonPrice.check chart32 29 = true := by
  decide +kernel

theorem price32_30 : ADCommonPrice.check chart32 30 = true := by
  decide +kernel

theorem price32_31 : ADCommonPrice.check chart32 31 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
