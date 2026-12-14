module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for primitive on [0,175). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkPrimitive000 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 0 16 := by
  have h : StarIntervalTable.rootChecks N roots 0 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive016 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 16 32 := by
  have h : StarIntervalTable.rootChecks N roots 16 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive032 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 32 48 := by
  have h : StarIntervalTable.rootChecks N roots 32 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive048 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 48 64 := by
  have h : StarIntervalTable.rootChecks N roots 48 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive064 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 64 80 := by
  have h : StarIntervalTable.rootChecks N roots 64 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive080 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 80 96 := by
  have h : StarIntervalTable.rootChecks N roots 80 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive096 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 96 112 := by
  have h : StarIntervalTable.rootChecks N roots 96 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive112 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 112 128 := by
  have h : StarIntervalTable.rootChecks N roots 112 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive128 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 128 144 := by
  have h : StarIntervalTable.rootChecks N roots 128 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive144 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 144 160 := by
  have h : StarIntervalTable.rootChecks N roots 144 16 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem chunkPrimitive160 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 160 175 := by
  have h : StarIntervalTable.rootChecks N roots 160 15 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.rootChecked h hl hu

theorem partPrimitive000 : StarSplit.Pass (StarIntervalTable.rootRow N roots) 0 175 :=
  (StarSplit.combine
    (StarSplit.combine
      (StarSplit.combine
        chunkPrimitive000
        chunkPrimitive016)
      (StarSplit.combine
        chunkPrimitive032
        (StarSplit.combine
          chunkPrimitive048
          chunkPrimitive064)))
    (StarSplit.combine
      (StarSplit.combine
        chunkPrimitive080
        (StarSplit.combine
          chunkPrimitive096
          chunkPrimitive112))
      (StarSplit.combine
        chunkPrimitive128
        (StarSplit.combine
          chunkPrimitive144
          chunkPrimitive160))))

end Conjectures.Erdos272.Middle.StarEntries.Cert
