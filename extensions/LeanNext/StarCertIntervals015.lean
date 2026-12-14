module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [15,18). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals015 : StarSplit.Pass (StarIntervalTable.row N table) 15 16 := by
  have h : StarIntervalTable.checks N table 15 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals016 : StarSplit.Pass (StarIntervalTable.row N table) 16 17 := by
  have h : StarIntervalTable.checks N table 16 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals017 : StarSplit.Pass (StarIntervalTable.row N table) 17 18 := by
  have h : StarIntervalTable.checks N table 17 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals015 : StarSplit.Pass (StarIntervalTable.row N table) 15 18 :=
  (StarSplit.combine
    chunkIntervals015
    (StarSplit.combine
      chunkIntervals016
      chunkIntervals017))

end Conjectures.Erdos272.Middle.StarEntries.Cert
