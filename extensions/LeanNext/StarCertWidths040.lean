module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [40,48). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths040 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 40 41 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 40 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths041 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 41 42 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 41 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths042 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 42 43 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 42 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths043 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 43 44 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 43 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths044 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 44 45 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 44 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths045 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 45 46 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 45 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths046 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 46 47 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 46 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths047 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 47 48 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 47 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths040 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 40 48 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths040
        chunkWidths041)
      (StarSplit.combine
        chunkWidths042
        chunkWidths043))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths044
        chunkWidths045)
      (StarSplit.combine
        chunkWidths046
        chunkWidths047)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
