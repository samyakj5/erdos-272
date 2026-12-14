module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [129,132). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals129 : StarSplit.Pass (StarIntervalTable.row N table) 129 130 := by
  have h : StarIntervalTable.checks N table 129 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals130 : StarSplit.Pass (StarIntervalTable.row N table) 130 131 := by
  have h : StarIntervalTable.checks N table 130 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals131 : StarSplit.Pass (StarIntervalTable.row N table) 131 132 := by
  have h : StarIntervalTable.checks N table 131 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals129 : StarSplit.Pass (StarIntervalTable.row N table) 129 132 :=
  (StarSplit.combine
    chunkIntervals129
    (StarSplit.combine
      chunkIntervals130
      chunkIntervals131))

end Conjectures.Erdos272.Middle.StarEntries.Cert
