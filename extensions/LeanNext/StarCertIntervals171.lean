module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [171,174). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals171 : StarSplit.Pass (StarIntervalTable.row N table) 171 172 := by
  have h : StarIntervalTable.checks N table 171 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals172 : StarSplit.Pass (StarIntervalTable.row N table) 172 173 := by
  have h : StarIntervalTable.checks N table 172 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals173 : StarSplit.Pass (StarIntervalTable.row N table) 173 174 := by
  have h : StarIntervalTable.checks N table 173 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals171 : StarSplit.Pass (StarIntervalTable.row N table) 171 174 :=
  (StarSplit.combine
    chunkIntervals171
    (StarSplit.combine
      chunkIntervals172
      chunkIntervals173))

end Conjectures.Erdos272.Middle.StarEntries.Cert
