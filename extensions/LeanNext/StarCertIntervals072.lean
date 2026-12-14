module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [72,75). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals072 : StarSplit.Pass (StarIntervalTable.row N table) 72 73 := by
  have h : StarIntervalTable.checks N table 72 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals073 : StarSplit.Pass (StarIntervalTable.row N table) 73 74 := by
  have h : StarIntervalTable.checks N table 73 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals074 : StarSplit.Pass (StarIntervalTable.row N table) 74 75 := by
  have h : StarIntervalTable.checks N table 74 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals072 : StarSplit.Pass (StarIntervalTable.row N table) 72 75 :=
  (StarSplit.combine
    chunkIntervals072
    (StarSplit.combine
      chunkIntervals073
      chunkIntervals074))

end Conjectures.Erdos272.Middle.StarEntries.Cert
