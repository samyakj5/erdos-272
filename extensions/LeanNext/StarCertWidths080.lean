module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [80,88). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths080 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 80 81 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 80 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths081 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 81 82 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 81 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths082 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 82 83 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 82 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths083 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 83 84 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 83 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths084 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 84 85 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 84 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths085 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 85 86 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 85 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths086 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 86 87 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 86 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths087 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 87 88 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 87 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths080 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 80 88 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths080
        chunkWidths081)
      (StarSplit.combine
        chunkWidths082
        chunkWidths083))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths084
        chunkWidths085)
      (StarSplit.combine
        chunkWidths086
        chunkWidths087)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
