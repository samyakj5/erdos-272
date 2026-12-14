module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for widths on [104,112). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkWidths104 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 104 105 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 104 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths105 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 105 106 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 105 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths106 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 106 107 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 106 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths107 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 107 108 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 107 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths108 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 108 109 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 108 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths109 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 109 110 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 109 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths110 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 110 111 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 110 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkWidths111 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 111 112 := by
  have h : StarSplit.allFrom (StarSplit.checkWidth D hull sheet) 111 1 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partWidths104 : StarSplit.Pass (StarSplit.checkWidth D hull sheet) 104 112 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths104
        chunkWidths105)
      (StarSplit.combine
        chunkWidths106
        chunkWidths107))
    (StarSplit.combine
      (StarSplit.combine
        chunkWidths108
        chunkWidths109)
      (StarSplit.combine
        chunkWidths110
        chunkWidths111)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
