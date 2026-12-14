module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [39,42). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals039 : StarSplit.Pass (StarIntervalTable.row N table) 39 40 := by
  have h : StarIntervalTable.checks N table 39 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals040 : StarSplit.Pass (StarIntervalTable.row N table) 40 41 := by
  have h : StarIntervalTable.checks N table 40 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals041 : StarSplit.Pass (StarIntervalTable.row N table) 41 42 := by
  have h : StarIntervalTable.checks N table 41 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals039 : StarSplit.Pass (StarIntervalTable.row N table) 39 42 :=
  (StarSplit.combine
    chunkIntervals039
    (StarSplit.combine
      chunkIntervals040
      chunkIntervals041))

end Conjectures.Erdos272.Middle.StarEntries.Cert
