module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [0,8). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths000 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 0 1 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 0 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths001 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 1 2 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 1 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths002 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 2 3 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 2 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths003 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 3 4 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 3 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths004 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 4 5 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 4 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths005 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 5 6 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 5 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths006 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 6 7 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 6 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths007 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 7 8 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 7 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths000 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 0 8 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths000
        chunkWidths001)
      (StarSplit.combine
        chunkWidths002
        chunkWidths003))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths004
        chunkWidths005)
      (StarSplit.combine
        chunkWidths006
        chunkWidths007)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
