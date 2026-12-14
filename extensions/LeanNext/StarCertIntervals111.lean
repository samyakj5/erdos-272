module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [111,114). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals111 : StarSplit.Pass (StarIntervalTable.row N table) 111 112 := by
  have h : StarIntervalTable.checks N table 111 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals112 : StarSplit.Pass (StarIntervalTable.row N table) 112 113 := by
  have h : StarIntervalTable.checks N table 112 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals113 : StarSplit.Pass (StarIntervalTable.row N table) 113 114 := by
  have h : StarIntervalTable.checks N table 113 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals111 : StarSplit.Pass (StarIntervalTable.row N table) 111 114 :=
  (StarSplit.combine
    chunkIntervals111
    (StarSplit.combine
      chunkIntervals112
      chunkIntervals113))

end Conjectures.Erdos272.Middle.StarEntries.Cert
