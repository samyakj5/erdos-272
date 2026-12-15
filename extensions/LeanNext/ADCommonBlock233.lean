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

-- Approximate comparison count 20727

theorem price32_23 : ADCommonPrice.check chart32 23 = true := by
  decide +kernel

theorem price32_24 : ADCommonPrice.check chart32 24 = true := by
  decide +kernel

theorem price32_25 : ADCommonPrice.check chart32 25 = true := by
  decide +kernel

theorem price32_26 : ADCommonPrice.check chart32 26 = true := by
  decide +kernel

theorem price32_27 : ADCommonPrice.check chart32 27 = true := by
  decide +kernel

theorem price32_28 : ADCommonPrice.check chart32 28 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
