module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [96,99). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals096 : StarSplit.Pass (StarIntervalTable.row N table) 96 97 := by
  have h : StarIntervalTable.checks N table 96 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals097 : StarSplit.Pass (StarIntervalTable.row N table) 97 98 := by
  have h : StarIntervalTable.checks N table 97 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals098 : StarSplit.Pass (StarIntervalTable.row N table) 98 99 := by
  have h : StarIntervalTable.checks N table 98 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals096 : StarSplit.Pass (StarIntervalTable.row N table) 96 99 :=
  (StarSplit.combine
    chunkIntervals096
    (StarSplit.combine
      chunkIntervals097
      chunkIntervals098))

end Conjectures.Erdos272.Middle.StarEntries.Cert
