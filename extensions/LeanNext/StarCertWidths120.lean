module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [120,128). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths120 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 120 121 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 120 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths121 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 121 122 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 121 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths122 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 122 123 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 122 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths123 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 123 124 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 123 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths124 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 124 125 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 124 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths125 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 125 126 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 125 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths126 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 126 127 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 126 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths127 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 127 128 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 127 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths120 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 120 128 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths120
        chunkWidths121)
      (StarSplit.combine
        chunkWidths122
        chunkWidths123))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths124
        chunkWidths125)
      (StarSplit.combine
        chunkWidths126
        chunkWidths127)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
