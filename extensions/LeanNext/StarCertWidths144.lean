module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [144,152). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths144 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 144 145 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 144 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths145 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 145 146 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 145 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths146 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 146 147 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 146 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths147 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 147 148 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 147 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths148 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 148 149 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 148 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths149 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 149 150 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 149 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths150 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 150 151 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 150 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths151 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 151 152 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 151 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths144 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 144 152 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths144
        chunkWidths145)
      (StarSplit.combine
        chunkWidths146
        chunkWidths147))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths148
        chunkWidths149)
      (StarSplit.combine
        chunkWidths150
        chunkWidths151)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
