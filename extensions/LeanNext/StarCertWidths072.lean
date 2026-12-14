module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [72,80). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths072 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 72 73 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 72 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths073 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 73 74 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 73 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths074 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 74 75 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 74 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths075 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 75 76 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 75 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths076 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 76 77 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 76 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths077 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 77 78 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 77 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths078 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 78 79 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 78 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths079 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 79 80 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 79 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths072 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 72 80 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths072
        chunkWidths073)
      (StarSplit.combine
        chunkWidths074
        chunkWidths075))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths076
        chunkWidths077)
      (StarSplit.combine
        chunkWidths078
        chunkWidths079)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
