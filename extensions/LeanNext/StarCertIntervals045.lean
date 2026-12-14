module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [45,48). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals045 : StarSplit.Pass (StarIntervalTable.row N table) 45 46 := by
  have h : StarIntervalTable.checks N table 45 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals046 : StarSplit.Pass (StarIntervalTable.row N table) 46 47 := by
  have h : StarIntervalTable.checks N table 46 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals047 : StarSplit.Pass (StarIntervalTable.row N table) 47 48 := by
  have h : StarIntervalTable.checks N table 47 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals045 : StarSplit.Pass (StarIntervalTable.row N table) 45 48 :=
  (StarSplit.combine
    chunkIntervals045
    (StarSplit.combine
      chunkIntervals046
      chunkIntervals047))

end Conjectures.Erdos272.Middle.StarEntries.Cert
