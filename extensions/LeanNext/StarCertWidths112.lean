module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [112,120). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths112 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 112 113 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 112 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths113 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 113 114 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 113 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths114 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 114 115 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 114 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths115 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 115 116 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 115 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths116 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 116 117 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 116 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths117 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 117 118 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 117 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths118 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 118 119 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 118 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths119 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 119 120 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 119 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths112 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 112 120 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths112
        chunkWidths113)
      (StarSplit.combine
        chunkWidths114
        chunkWidths115))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths116
        chunkWidths117)
      (StarSplit.combine
        chunkWidths118
        chunkWidths119)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
