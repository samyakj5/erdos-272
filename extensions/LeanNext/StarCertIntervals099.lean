module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [99,102). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals099 : StarSplit.Pass (StarIntervalTable.row N table) 99 100 := by
  have h : StarIntervalTable.checks N table 99 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals100 : StarSplit.Pass (StarIntervalTable.row N table) 100 101 := by
  have h : StarIntervalTable.checks N table 100 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals101 : StarSplit.Pass (StarIntervalTable.row N table) 101 102 := by
  have h : StarIntervalTable.checks N table 101 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals099 : StarSplit.Pass (StarIntervalTable.row N table) 99 102 :=
  (StarSplit.combine
    chunkIntervals099
    (StarSplit.combine
      chunkIntervals100
      chunkIntervals101))

end Conjectures.Erdos272.Middle.StarEntries.Cert
