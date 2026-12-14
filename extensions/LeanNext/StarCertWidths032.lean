module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [32,40). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths032 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 32 33 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 32 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths033 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 33 34 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 33 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths034 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 34 35 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 34 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths035 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 35 36 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 35 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths036 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 36 37 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 36 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths037 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 37 38 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 37 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths038 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 38 39 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 38 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths039 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 39 40 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 39 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths032 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 32 40 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths032
        chunkWidths033)
      (StarSplit.combine
        chunkWidths034
        chunkWidths035))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths036
        chunkWidths037)
      (StarSplit.combine
        chunkWidths038
        chunkWidths039)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
