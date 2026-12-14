module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [152,160). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths152 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 152 153 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 152 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths153 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 153 154 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 153 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths154 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 154 155 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 154 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths155 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 155 156 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 155 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths156 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 156 157 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 156 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths157 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 157 158 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 157 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths158 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 158 159 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 158 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths159 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 159 160 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 159 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths152 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 152 160 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths152
        chunkWidths153)
      (StarSplit.combine
        chunkWidths154
        chunkWidths155))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths156
        chunkWidths157)
      (StarSplit.combine
        chunkWidths158
        chunkWidths159)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
