module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [12,15). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals012 : StarSplit.Pass (StarIntervalTable.row N table) 12 13 := by
  have h : StarIntervalTable.checks N table 12 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals013 : StarSplit.Pass (StarIntervalTable.row N table) 13 14 := by
  have h : StarIntervalTable.checks N table 13 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals014 : StarSplit.Pass (StarIntervalTable.row N table) 14 15 := by
  have h : StarIntervalTable.checks N table 14 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals012 : StarSplit.Pass (StarIntervalTable.row N table) 12 15 :=
  (StarSplit.combine
    chunkIntervals012
    (StarSplit.combine
      chunkIntervals013
      chunkIntervals014))

end Conjectures.Erdos272.Middle.StarEntries.Cert
