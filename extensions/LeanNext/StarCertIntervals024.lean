module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [24,27). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals024 : StarSplit.Pass (StarIntervalTable.row N table) 24 25 := by
  have h : StarIntervalTable.checks N table 24 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals025 : StarSplit.Pass (StarIntervalTable.row N table) 25 26 := by
  have h : StarIntervalTable.checks N table 25 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals026 : StarSplit.Pass (StarIntervalTable.row N table) 26 27 := by
  have h : StarIntervalTable.checks N table 26 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals024 : StarSplit.Pass (StarIntervalTable.row N table) 24 27 :=
  (StarSplit.combine
    chunkIntervals024
    (StarSplit.combine
      chunkIntervals025
      chunkIntervals026))

end Conjectures.Erdos272.Middle.StarEntries.Cert
