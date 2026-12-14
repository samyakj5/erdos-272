module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [105,108). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals105 : StarSplit.Pass (StarIntervalTable.row N table) 105 106 := by
  have h : StarIntervalTable.checks N table 105 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals106 : StarSplit.Pass (StarIntervalTable.row N table) 106 107 := by
  have h : StarIntervalTable.checks N table 106 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals107 : StarSplit.Pass (StarIntervalTable.row N table) 107 108 := by
  have h : StarIntervalTable.checks N table 107 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals105 : StarSplit.Pass (StarIntervalTable.row N table) 105 108 :=
  (StarSplit.combine
    chunkIntervals105
    (StarSplit.combine
      chunkIntervals106
      chunkIntervals107))

end Conjectures.Erdos272.Middle.StarEntries.Cert
