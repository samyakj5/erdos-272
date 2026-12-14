module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [93,96). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals093 : StarSplit.Pass (StarIntervalTable.row N table) 93 94 := by
  have h : StarIntervalTable.checks N table 93 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals094 : StarSplit.Pass (StarIntervalTable.row N table) 94 95 := by
  have h : StarIntervalTable.checks N table 94 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals095 : StarSplit.Pass (StarIntervalTable.row N table) 95 96 := by
  have h : StarIntervalTable.checks N table 95 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals093 : StarSplit.Pass (StarIntervalTable.row N table) 93 96 :=
  (StarSplit.combine
    chunkIntervals093
    (StarSplit.combine
      chunkIntervals094
      chunkIntervals095))

end Conjectures.Erdos272.Middle.StarEntries.Cert
