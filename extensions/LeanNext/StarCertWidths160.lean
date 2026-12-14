module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [160,168). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths160 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 160 161 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 160 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths161 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 161 162 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 161 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths162 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 162 163 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 162 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths163 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 163 164 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 163 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths164 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 164 165 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 164 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths165 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 165 166 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 165 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths166 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 166 167 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 166 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths167 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 167 168 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 167 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths160 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 160 168 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths160
        chunkWidths161)
      (StarSplit.combine
        chunkWidths162
        chunkWidths163))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths164
        chunkWidths165)
      (StarSplit.combine
        chunkWidths166
        chunkWidths167)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
