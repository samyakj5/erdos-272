module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [21,24). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals021 : StarSplit.Pass (StarIntervalTable.row N table) 21 22 := by
  have h : StarIntervalTable.checks N table 21 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals022 : StarSplit.Pass (StarIntervalTable.row N table) 22 23 := by
  have h : StarIntervalTable.checks N table 22 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals023 : StarSplit.Pass (StarIntervalTable.row N table) 23 24 := by
  have h : StarIntervalTable.checks N table 23 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals021 : StarSplit.Pass (StarIntervalTable.row N table) 21 24 :=
  (StarSplit.combine
    chunkIntervals021
    (StarSplit.combine
      chunkIntervals022
      chunkIntervals023))

end Conjectures.Erdos272.Middle.StarEntries.Cert
