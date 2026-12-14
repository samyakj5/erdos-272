module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [8,16). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths008 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 8 9 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 8 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths009 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 9 10 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 9 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths010 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 10 11 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 10 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths011 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 11 12 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 11 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths012 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 12 13 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 12 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths013 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 13 14 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 13 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths014 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 14 15 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 14 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths015 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 15 16 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 15 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths008 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 8 16 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths008
        chunkWidths009)
      (StarSplit.combine
        chunkWidths010
        chunkWidths011))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths012
        chunkWidths013)
      (StarSplit.combine
        chunkWidths014
        chunkWidths015)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
