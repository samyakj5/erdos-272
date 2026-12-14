module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [42,45). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals042 : StarSplit.Pass (StarIntervalTable.row N table) 42 43 := by
  have h : StarIntervalTable.checks N table 42 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals043 : StarSplit.Pass (StarIntervalTable.row N table) 43 44 := by
  have h : StarIntervalTable.checks N table 43 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals044 : StarSplit.Pass (StarIntervalTable.row N table) 44 45 := by
  have h : StarIntervalTable.checks N table 44 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals042 : StarSplit.Pass (StarIntervalTable.row N table) 42 45 :=
  (StarSplit.combine
    chunkIntervals042
    (StarSplit.combine
      chunkIntervals043
      chunkIntervals044))

end Conjectures.Erdos272.Middle.StarEntries.Cert
