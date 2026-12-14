module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [132,135). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals132 : StarSplit.Pass (StarIntervalTable.row N table) 132 133 := by
  have h : StarIntervalTable.checks N table 132 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals133 : StarSplit.Pass (StarIntervalTable.row N table) 133 134 := by
  have h : StarIntervalTable.checks N table 133 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals134 : StarSplit.Pass (StarIntervalTable.row N table) 134 135 := by
  have h : StarIntervalTable.checks N table 134 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals132 : StarSplit.Pass (StarIntervalTable.row N table) 132 135 :=
  (StarSplit.combine
    chunkIntervals132
    (StarSplit.combine
      chunkIntervals133
      chunkIntervals134))

end Conjectures.Erdos272.Middle.StarEntries.Cert
