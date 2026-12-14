module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [147,150). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals147 : StarSplit.Pass (StarIntervalTable.row N table) 147 148 := by
  have h : StarIntervalTable.checks N table 147 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals148 : StarSplit.Pass (StarIntervalTable.row N table) 148 149 := by
  have h : StarIntervalTable.checks N table 148 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals149 : StarSplit.Pass (StarIntervalTable.row N table) 149 150 := by
  have h : StarIntervalTable.checks N table 149 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals147 : StarSplit.Pass (StarIntervalTable.row N table) 147 150 :=
  (StarSplit.combine
    chunkIntervals147
    (StarSplit.combine
      chunkIntervals148
      chunkIntervals149))

end Conjectures.Erdos272.Middle.StarEntries.Cert
