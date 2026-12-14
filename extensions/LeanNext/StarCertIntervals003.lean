module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [3,6). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals003 : StarSplit.Pass (StarIntervalTable.row N table) 3 4 := by
  have h : StarIntervalTable.checks N table 3 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals004 : StarSplit.Pass (StarIntervalTable.row N table) 4 5 := by
  have h : StarIntervalTable.checks N table 4 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals005 : StarSplit.Pass (StarIntervalTable.row N table) 5 6 := by
  have h : StarIntervalTable.checks N table 5 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals003 : StarSplit.Pass (StarIntervalTable.row N table) 3 6 :=
  (StarSplit.combine
    chunkIntervals003
    (StarSplit.combine
      chunkIntervals004
      chunkIntervals005))

end Conjectures.Erdos272.Middle.StarEntries.Cert
