module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [51,54). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals051 : StarSplit.Pass (StarIntervalTable.row N table) 51 52 := by
  have h : StarIntervalTable.checks N table 51 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals052 : StarSplit.Pass (StarIntervalTable.row N table) 52 53 := by
  have h : StarIntervalTable.checks N table 52 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals053 : StarSplit.Pass (StarIntervalTable.row N table) 53 54 := by
  have h : StarIntervalTable.checks N table 53 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals051 : StarSplit.Pass (StarIntervalTable.row N table) 51 54 :=
  (StarSplit.combine
    chunkIntervals051
    (StarSplit.combine
      chunkIntervals052
      chunkIntervals053))

end Conjectures.Erdos272.Middle.StarEntries.Cert
