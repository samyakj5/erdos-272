module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for supporting on [129,175). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkSupporting129 : StarSplit.Pass (StarSplit.checkRoot D hull N) 129 137 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 129 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting137 : StarSplit.Pass (StarSplit.checkRoot D hull N) 137 145 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 137 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting145 : StarSplit.Pass (StarSplit.checkRoot D hull N) 145 153 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 145 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting153 : StarSplit.Pass (StarSplit.checkRoot D hull N) 153 161 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 153 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting161 : StarSplit.Pass (StarSplit.checkRoot D hull N) 161 169 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 161 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting169 : StarSplit.Pass (StarSplit.checkRoot D hull N) 169 175 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 169 6 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partSupporting129 : StarSplit.Pass (StarSplit.checkRoot D hull N) 129 175 :=
  (StarSplit.combine
    (StarSplit.combine
      chunkSupporting129
      (StarSplit.combine
        chunkSupporting137
        chunkSupporting145))
    (StarSplit.combine
      chunkSupporting153
      (StarSplit.combine
        chunkSupporting161
        chunkSupporting169)))

end Conjectures.Erdos272.Middle.StarEntries.Cert
