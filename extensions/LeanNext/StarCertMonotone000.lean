module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for monotone on [0,173). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkMonotone000 : StarSplit.Pass (StarSplit.checkMono sheet) 0 16 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 0 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone016 : StarSplit.Pass (StarSplit.checkMono sheet) 16 32 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 16 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone032 : StarSplit.Pass (StarSplit.checkMono sheet) 32 48 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 32 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone048 : StarSplit.Pass (StarSplit.checkMono sheet) 48 64 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 48 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone064 : StarSplit.Pass (StarSplit.checkMono sheet) 64 80 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 64 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone080 : StarSplit.Pass (StarSplit.checkMono sheet) 80 96 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 80 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone096 : StarSplit.Pass (StarSplit.checkMono sheet) 96 112 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 96 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone112 : StarSplit.Pass (StarSplit.checkMono sheet) 112 128 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 112 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone128 : StarSplit.Pass (StarSplit.checkMono sheet) 128 144 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 128 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone144 : StarSplit.Pass (StarSplit.checkMono sheet) 144 160 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 144 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkMonotone160 : StarSplit.Pass (StarSplit.checkMono sheet) 160 173 := by
  have h : StarSplit.allFrom (StarSplit.checkMono sheet) 160 13 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partMonotone000 : StarSplit.Pass (StarSplit.checkMono sheet) 0 173 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkMonotone000
        chunkMonotone016)
      (StarSplit.combine
        chunkMonotone032
        (StarSplit.combine
          chunkMonotone048
          chunkMonotone064)))
    (StarSplit.combine
      (StarSplit.combine
        chunkMonotone080
        (StarSplit.combine
          chunkMonotone096
          chunkMonotone112))
      (StarSplit.combine
        chunkMonotone128
        (StarSplit.combine
          chunkMonotone144
          chunkMonotone160))))

end Conjectures.Erdos272.Middle.StarEntries.Cert
