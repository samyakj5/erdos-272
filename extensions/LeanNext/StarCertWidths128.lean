module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [128,136). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths128 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 128 129 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 128 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths129 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 129 130 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 129 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths130 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 130 131 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 130 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths131 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 131 132 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 131 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths132 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 132 133 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 132 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths133 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 133 134 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 133 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths134 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 134 135 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 134 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths135 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 135 136 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 135 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths128 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 128 136 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths128
        chunkWidths129)
      (StarSplit.combine
        chunkWidths130
        chunkWidths131))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths132
        chunkWidths133)
      (StarSplit.combine
        chunkWidths134
        chunkWidths135)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
