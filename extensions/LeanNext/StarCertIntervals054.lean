module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [54,57). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals054 : StarSplit.Pass (StarIntervalTable.row N table) 54 55 := by
  have h : StarIntervalTable.checks N table 54 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals055 : StarSplit.Pass (StarIntervalTable.row N table) 55 56 := by
  have h : StarIntervalTable.checks N table 55 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals056 : StarSplit.Pass (StarIntervalTable.row N table) 56 57 := by
  have h : StarIntervalTable.checks N table 56 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals054 : StarSplit.Pass (StarIntervalTable.row N table) 54 57 :=
  (StarSplit.combine
    chunkIntervals054
    (StarSplit.combine
      chunkIntervals055
      chunkIntervals056))

end Conjectures.Erdos272.Middle.StarEntries.Cert
