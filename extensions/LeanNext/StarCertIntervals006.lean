module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [6,9). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals006 : StarSplit.Pass (StarIntervalTable.row N table) 6 7 := by
  have h : StarIntervalTable.checks N table 6 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals007 : StarSplit.Pass (StarIntervalTable.row N table) 7 8 := by
  have h : StarIntervalTable.checks N table 7 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals008 : StarSplit.Pass (StarIntervalTable.row N table) 8 9 := by
  have h : StarIntervalTable.checks N table 8 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals006 : StarSplit.Pass (StarIntervalTable.row N table) 6 9 :=
  (StarSplit.combine
    chunkIntervals006
    (StarSplit.combine
      chunkIntervals007
      chunkIntervals008))

end Conjectures.Erdos272.Middle.StarEntries.Cert
