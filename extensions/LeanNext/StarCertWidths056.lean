module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [56,64). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths056 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 56 57 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 56 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths057 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 57 58 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 57 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths058 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 58 59 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 58 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths059 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 59 60 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 59 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths060 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 60 61 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 60 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths061 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 61 62 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 61 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths062 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 62 63 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 62 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths063 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 63 64 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 63 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths056 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 56 64 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths056
        chunkWidths057)
      (StarSplit.combine
        chunkWidths058
        chunkWidths059))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths060
        chunkWidths061)
      (StarSplit.combine
        chunkWidths062
        chunkWidths063)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
