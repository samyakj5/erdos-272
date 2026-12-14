module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [60,63). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals060 : StarSplit.Pass (StarIntervalTable.row N table) 60 61 := by
  have h : StarIntervalTable.checks N table 60 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals061 : StarSplit.Pass (StarIntervalTable.row N table) 61 62 := by
  have h : StarIntervalTable.checks N table 61 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals062 : StarSplit.Pass (StarIntervalTable.row N table) 62 63 := by
  have h : StarIntervalTable.checks N table 62 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals060 : StarSplit.Pass (StarIntervalTable.row N table) 60 63 :=
  (StarSplit.combine
    chunkIntervals060
    (StarSplit.combine
      chunkIntervals061
      chunkIntervals062))

end Conjectures.Erdos272.Middle.StarEntries.Cert
