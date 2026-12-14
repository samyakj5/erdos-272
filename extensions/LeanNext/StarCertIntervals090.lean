module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [90,93). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals090 : StarSplit.Pass (StarIntervalTable.row N table) 90 91 := by
  have h : StarIntervalTable.checks N table 90 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals091 : StarSplit.Pass (StarIntervalTable.row N table) 91 92 := by
  have h : StarIntervalTable.checks N table 91 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals092 : StarSplit.Pass (StarIntervalTable.row N table) 92 93 := by
  have h : StarIntervalTable.checks N table 92 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals090 : StarSplit.Pass (StarIntervalTable.row N table) 90 93 :=
  (StarSplit.combine
    chunkIntervals090
    (StarSplit.combine
      chunkIntervals091
      chunkIntervals092))

end Conjectures.Erdos272.Middle.StarEntries.Cert
