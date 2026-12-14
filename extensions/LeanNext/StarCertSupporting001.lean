module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for supporting on [1,129). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkSupporting001 : StarSplit.Pass (StarSplit.checkRoot D hull N) 1 9 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 1 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting009 : StarSplit.Pass (StarSplit.checkRoot D hull N) 9 17 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 9 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting017 : StarSplit.Pass (StarSplit.checkRoot D hull N) 17 25 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 17 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting025 : StarSplit.Pass (StarSplit.checkRoot D hull N) 25 33 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 25 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting033 : StarSplit.Pass (StarSplit.checkRoot D hull N) 33 41 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 33 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting041 : StarSplit.Pass (StarSplit.checkRoot D hull N) 41 49 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 41 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting049 : StarSplit.Pass (StarSplit.checkRoot D hull N) 49 57 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 49 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting057 : StarSplit.Pass (StarSplit.checkRoot D hull N) 57 65 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 57 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting065 : StarSplit.Pass (StarSplit.checkRoot D hull N) 65 73 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 65 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting073 : StarSplit.Pass (StarSplit.checkRoot D hull N) 73 81 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 73 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting081 : StarSplit.Pass (StarSplit.checkRoot D hull N) 81 89 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 81 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting089 : StarSplit.Pass (StarSplit.checkRoot D hull N) 89 97 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 89 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting097 : StarSplit.Pass (StarSplit.checkRoot D hull N) 97 105 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 97 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting105 : StarSplit.Pass (StarSplit.checkRoot D hull N) 105 113 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 105 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting113 : StarSplit.Pass (StarSplit.checkRoot D hull N) 113 121 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 113 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkSupporting121 : StarSplit.Pass (StarSplit.checkRoot D hull N) 121 129 := by
  have h : StarSplit.allFrom (StarSplit.checkRoot D hull N) 121 8 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partSupporting001 : StarSplit.Pass (StarSplit.checkRoot D hull N) 1 129 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          chunkSupporting001
          chunkSupporting009)
        (StarSplit.combine
          chunkSupporting017
          chunkSupporting025))
      (StarSplit.combine
        (StarSplit.combine
          chunkSupporting033
          chunkSupporting041)
        (StarSplit.combine
          chunkSupporting049
          chunkSupporting057)))
    (StarSplit.combine
      (StarSplit.combine
        (StarSplit.combine
          chunkSupporting065
          chunkSupporting073)
        (StarSplit.combine
          chunkSupporting081
          chunkSupporting089))
      (StarSplit.combine
        (StarSplit.combine
          chunkSupporting097
          chunkSupporting105)
        (StarSplit.combine
          chunkSupporting113
          chunkSupporting121))))

end Conjectures.Erdos272.Middle.StarEntries.Cert
