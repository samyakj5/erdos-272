module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [64,72). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths064 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 64 65 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 64 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths065 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 65 66 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 65 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths066 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 66 67 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 66 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths067 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 67 68 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 67 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths068 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 68 69 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 68 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths069 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 69 70 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 69 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths070 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 70 71 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 70 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths071 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 71 72 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 71 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths064 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 64 72 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths064
        chunkWidths065)
      (StarSplit.combine
        chunkWidths066
        chunkWidths067))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths068
        chunkWidths069)
      (StarSplit.combine
        chunkWidths070
        chunkWidths071)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
