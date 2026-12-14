module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [117,120). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals117 : StarSplit.Pass (StarIntervalTable.row N table) 117 118 := by
  have h : StarIntervalTable.checks N table 117 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals118 : StarSplit.Pass (StarIntervalTable.row N table) 118 119 := by
  have h : StarIntervalTable.checks N table 118 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals119 : StarSplit.Pass (StarIntervalTable.row N table) 119 120 := by
  have h : StarIntervalTable.checks N table 119 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals117 : StarSplit.Pass (StarIntervalTable.row N table) 117 120 :=
  (StarSplit.combine
    chunkIntervals117
    (StarSplit.combine
      chunkIntervals118
      chunkIntervals119))

end Conjectures.Erdos272.Middle.StarEntries.Cert
