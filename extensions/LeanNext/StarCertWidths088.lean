module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [88,96). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths088 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 88 89 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 88 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths089 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 89 90 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 89 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths090 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 90 91 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 90 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths091 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 91 92 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 91 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths092 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 92 93 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 92 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths093 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 93 94 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 93 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths094 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 94 95 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 94 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths095 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 95 96 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 95 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths088 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 88 96 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths088
        chunkWidths089)
      (StarSplit.combine
        chunkWidths090
        chunkWidths091))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths092
        chunkWidths093)
      (StarSplit.combine
        chunkWidths094
        chunkWidths095)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
