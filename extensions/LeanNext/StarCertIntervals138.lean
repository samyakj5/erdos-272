module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [138,141). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals138 : StarSplit.Pass (StarIntervalTable.row N table) 138 139 := by
  have h : StarIntervalTable.checks N table 138 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals139 : StarSplit.Pass (StarIntervalTable.row N table) 139 140 := by
  have h : StarIntervalTable.checks N table 139 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals140 : StarSplit.Pass (StarIntervalTable.row N table) 140 141 := by
  have h : StarIntervalTable.checks N table 140 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals138 : StarSplit.Pass (StarIntervalTable.row N table) 138 141 :=
  (StarSplit.combine
    chunkIntervals138
    (StarSplit.combine
      chunkIntervals139
      chunkIntervals140))

end Conjectures.Erdos272.Middle.StarEntries.Cert
