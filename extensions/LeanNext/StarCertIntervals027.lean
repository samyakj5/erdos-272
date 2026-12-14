module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [27,30). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals027 : StarSplit.Pass (StarIntervalTable.row N table) 27 28 := by
  have h : StarIntervalTable.checks N table 27 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals028 : StarSplit.Pass (StarIntervalTable.row N table) 28 29 := by
  have h : StarIntervalTable.checks N table 28 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals029 : StarSplit.Pass (StarIntervalTable.row N table) 29 30 := by
  have h : StarIntervalTable.checks N table 29 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals027 : StarSplit.Pass (StarIntervalTable.row N table) 27 30 :=
  (StarSplit.combine
    chunkIntervals027
    (StarSplit.combine
      chunkIntervals028
      chunkIntervals029))

end Conjectures.Erdos272.Middle.StarEntries.Cert
