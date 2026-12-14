module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [96,104). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths096 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 96 97 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 96 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths097 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 97 98 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 97 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths098 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 98 99 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 98 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths099 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 99 100 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 99 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths100 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 100 101 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 100 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths101 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 101 102 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 101 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths102 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 102 103 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 102 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths103 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 103 104 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 103 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths096 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 96 104 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths096
        chunkWidths097)
      (StarSplit.combine
        chunkWidths098
        chunkWidths099))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths100
        chunkWidths101)
      (StarSplit.combine
        chunkWidths102
        chunkWidths103)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
