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

-- Approximate comparison count 22187

theorem intervals32_17 : ADCommon.checks 32 chart32.grid 17 16 = true := by
  decide +kernel

theorem pair32_0 : scan (fun k => ADNarrow.line chart32 32 (0+k)) 32 = true := by
  decide +kernel

theorem price32_9 : ADCommonPrice.check chart32 9 = true := by
  decide +kernel

theorem price32_10 : ADCommonPrice.check chart32 10 = true := by
  decide +kernel

theorem price32_11 : ADCommonPrice.check chart32 11 = true := by
  decide +kernel

theorem price32_12 : ADCommonPrice.check chart32 12 = true := by
  decide +kernel

theorem price32_13 : ADCommonPrice.check chart32 13 = true := by
  decide +kernel

theorem price32_14 : ADCommonPrice.check chart32 14 = true := by
  decide +kernel

theorem price32_15 : ADCommonPrice.check chart32 15 = true := by
  decide +kernel

theorem price32_16 : ADCommonPrice.check chart32 16 = true := by
  decide +kernel

theorem price32_17 : ADCommonPrice.check chart32 17 = true := by
  decide +kernel

theorem price32_18 : ADCommonPrice.check chart32 18 = true := by
  decide +kernel

theorem price32_19 : ADCommonPrice.check chart32 19 = true := by
  decide +kernel

theorem price32_20 : ADCommonPrice.check chart32 20 = true := by
  decide +kernel

theorem price32_21 : ADCommonPrice.check chart32 21 = true := by
  decide +kernel

theorem price32_22 : ADCommonPrice.check chart32 22 = true := by
  decide +kernel


end
end Conjectures.Erdos272.Middle.ADCommonData
