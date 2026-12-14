module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [165,168). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals165 : StarSplit.Pass (StarIntervalTable.row N table) 165 166 := by
  have h : StarIntervalTable.checks N table 165 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals166 : StarSplit.Pass (StarIntervalTable.row N table) 166 167 := by
  have h : StarIntervalTable.checks N table 166 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals167 : StarSplit.Pass (StarIntervalTable.row N table) 167 168 := by
  have h : StarIntervalTable.checks N table 167 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals165 : StarSplit.Pass (StarIntervalTable.row N table) 165 168 :=
  (StarSplit.combine
    chunkIntervals165
    (StarSplit.combine
      chunkIntervals166
      chunkIntervals167))

end Conjectures.Erdos272.Middle.StarEntries.Cert
