module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [81,84). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals081 : StarSplit.Pass (StarIntervalTable.row N table) 81 82 := by
  have h : StarIntervalTable.checks N table 81 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals082 : StarSplit.Pass (StarIntervalTable.row N table) 82 83 := by
  have h : StarIntervalTable.checks N table 82 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals083 : StarSplit.Pass (StarIntervalTable.row N table) 83 84 := by
  have h : StarIntervalTable.checks N table 83 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals081 : StarSplit.Pass (StarIntervalTable.row N table) 81 84 :=
  (StarSplit.combine
    chunkIntervals081
    (StarSplit.combine
      chunkIntervals082
      chunkIntervals083))

end Conjectures.Erdos272.Middle.StarEntries.Cert
