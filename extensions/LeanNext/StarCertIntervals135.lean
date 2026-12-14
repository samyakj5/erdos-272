module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [135,138). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals135 : StarSplit.Pass (StarIntervalTable.row N table) 135 136 := by
  have h : StarIntervalTable.checks N table 135 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals136 : StarSplit.Pass (StarIntervalTable.row N table) 136 137 := by
  have h : StarIntervalTable.checks N table 136 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals137 : StarSplit.Pass (StarIntervalTable.row N table) 137 138 := by
  have h : StarIntervalTable.checks N table 137 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals135 : StarSplit.Pass (StarIntervalTable.row N table) 135 138 :=
  (StarSplit.combine
    chunkIntervals135
    (StarSplit.combine
      chunkIntervals136
      chunkIntervals137))

end Conjectures.Erdos272.Middle.StarEntries.Cert
