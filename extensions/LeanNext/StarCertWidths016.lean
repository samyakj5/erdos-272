module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [16,24). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths016 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 16 17 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 16 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths017 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 17 18 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 17 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths018 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 18 19 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 18 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths019 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 19 20 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 19 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths020 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 20 21 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 20 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths021 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 21 22 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 21 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths022 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 22 23 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 22 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths023 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 23 24 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 23 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths016 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 16 24 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths016
        chunkWidths017)
      (StarSplit.combine
        chunkWidths018
        chunkWidths019))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths020
        chunkWidths021)
      (StarSplit.combine
        chunkWidths022
        chunkWidths023)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
