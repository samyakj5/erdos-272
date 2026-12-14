module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [0,3). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals000 : StarSplit.Pass (StarIntervalTable.row N table) 0 1 := by
  have h : StarIntervalTable.checks N table 0 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals001 : StarSplit.Pass (StarIntervalTable.row N table) 1 2 := by
  have h : StarIntervalTable.checks N table 1 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals002 : StarSplit.Pass (StarIntervalTable.row N table) 2 3 := by
  have h : StarIntervalTable.checks N table 2 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals000 : StarSplit.Pass (StarIntervalTable.row N table) 0 3 :=
  (StarSplit.combine
    chunkIntervals000
    (StarSplit.combine
      chunkIntervals001
      chunkIntervals002))

end Conjectures.Erdos272.Middle.StarEntries.Cert
