module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [102,105). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals102 : StarSplit.Pass (StarIntervalTable.row N table) 102 103 := by
  have h : StarIntervalTable.checks N table 102 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals103 : StarSplit.Pass (StarIntervalTable.row N table) 103 104 := by
  have h : StarIntervalTable.checks N table 103 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals104 : StarSplit.Pass (StarIntervalTable.row N table) 104 105 := by
  have h : StarIntervalTable.checks N table 104 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals102 : StarSplit.Pass (StarIntervalTable.row N table) 102 105 :=
  (StarSplit.combine
    chunkIntervals102
    (StarSplit.combine
      chunkIntervals103
      chunkIntervals104))

end Conjectures.Erdos272.Middle.StarEntries.Cert
