module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [48,56). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths048 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 48 49 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 48 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths049 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 49 50 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 49 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths050 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 50 51 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 50 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths051 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 51 52 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 51 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths052 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 52 53 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 52 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths053 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 53 54 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 53 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths054 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 54 55 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 54 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths055 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 55 56 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 55 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths048 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 48 56 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths048
        chunkWidths049)
      (StarSplit.combine
        chunkWidths050
        chunkWidths051))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths052
        chunkWidths053)
      (StarSplit.combine
        chunkWidths054
        chunkWidths055)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
