module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [162,165). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals162 : StarSplit.Pass (StarIntervalTable.row N table) 162 163 := by
  have h : StarIntervalTable.checks N table 162 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals163 : StarSplit.Pass (StarIntervalTable.row N table) 163 164 := by
  have h : StarIntervalTable.checks N table 163 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals164 : StarSplit.Pass (StarIntervalTable.row N table) 164 165 := by
  have h : StarIntervalTable.checks N table 164 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals162 : StarSplit.Pass (StarIntervalTable.row N table) 162 165 :=
  (StarSplit.combine
    chunkIntervals162
    (StarSplit.combine
      chunkIntervals163
      chunkIntervals164))

end Conjectures.Erdos272.Middle.StarEntries.Cert
