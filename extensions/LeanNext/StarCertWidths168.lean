module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [168,173). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths168 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 168 169 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 168 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths169 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 169 170 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 169 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths170 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 170 171 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 170 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths171 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 171 172 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 171 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths172 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 172 173 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 172 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths168 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 168 173 :=
  (StarSplit.combine
    (StarSplit.combine
      chunkWidths168
      chunkWidths169)
    (StarSplit.combine
      chunkWidths170
      (StarSplit.combine
        chunkWidths171
        chunkWidths172)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
