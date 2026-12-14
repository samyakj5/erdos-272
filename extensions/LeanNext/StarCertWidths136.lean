module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [136,144). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths136 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 136 137 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 136 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths137 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 137 138 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 137 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths138 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 138 139 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 138 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths139 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 139 140 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 139 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths140 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 140 141 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 140 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths141 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 141 142 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 141 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths142 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 142 143 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 142 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths143 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 143 144 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 143 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths136 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 136 144 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths136
        chunkWidths137)
      (StarSplit.combine
        chunkWidths138
        chunkWidths139))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths140
        chunkWidths141)
      (StarSplit.combine
        chunkWidths142
        chunkWidths143)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
