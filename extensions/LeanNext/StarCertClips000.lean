module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for clips on [0,173). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkClips000 : StarSplit.Pass (StarSplit.checkClip hull N) 0 16 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 0 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips016 : StarSplit.Pass (StarSplit.checkClip hull N) 16 32 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 16 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips032 : StarSplit.Pass (StarSplit.checkClip hull N) 32 48 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 32 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips048 : StarSplit.Pass (StarSplit.checkClip hull N) 48 64 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 48 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips064 : StarSplit.Pass (StarSplit.checkClip hull N) 64 80 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 64 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips080 : StarSplit.Pass (StarSplit.checkClip hull N) 80 96 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 80 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips096 : StarSplit.Pass (StarSplit.checkClip hull N) 96 112 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 96 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips112 : StarSplit.Pass (StarSplit.checkClip hull N) 112 128 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 112 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips128 : StarSplit.Pass (StarSplit.checkClip hull N) 128 144 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 128 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips144 : StarSplit.Pass (StarSplit.checkClip hull N) 144 160 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 144 16 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem chunkClips160 : StarSplit.Pass (StarSplit.checkClip hull N) 160 173 := by
  have h : StarSplit.allFrom (StarSplit.checkClip hull N) 160 13 = true := by decide +kernel
  exact StarSplit.checked h le_rfl

theorem partClips000 : StarSplit.Pass (StarSplit.checkClip hull N) 0 173 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkClips000
        chunkClips016)
      (StarSplit.combine
        chunkClips032
        (StarSplit.combine
          chunkClips048
          chunkClips064)))
    (StarSplit.combine
      (StarSplit.combine
        chunkClips080
        (StarSplit.combine
          chunkClips096
          chunkClips112))
      (StarSplit.combine
        chunkClips128
        (StarSplit.combine
          chunkClips144
          chunkClips160))))

end Conjectures.Erdos272.Middle.StarEntries.Cert
