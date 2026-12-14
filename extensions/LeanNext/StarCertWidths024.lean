module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [24,32). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths024 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 24 25 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 24 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths025 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 25 26 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 25 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths026 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 26 27 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 26 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths027 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 27 28 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 27 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths028 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 28 29 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 28 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths029 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 29 30 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 29 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths030 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 30 31 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 30 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths031 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 31 32 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 31 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths024 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 24 32 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths024
        chunkWidths025)
      (StarSplit.combine
        chunkWidths026
        chunkWidths027))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths028
        chunkWidths029)
      (StarSplit.combine
        chunkWidths030
        chunkWidths031)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
