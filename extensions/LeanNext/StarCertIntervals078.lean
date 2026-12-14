module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [78,81). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals078 : StarSplit.Pass (StarIntervalTable.row N table) 78 79 := by
  have h : StarIntervalTable.checks N table 78 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals079 : StarSplit.Pass (StarIntervalTable.row N table) 79 80 := by
  have h : StarIntervalTable.checks N table 79 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals080 : StarSplit.Pass (StarIntervalTable.row N table) 80 81 := by
  have h : StarIntervalTable.checks N table 80 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals078 : StarSplit.Pass (StarIntervalTable.row N table) 78 81 :=
  (StarSplit.combine
    chunkIntervals078
    (StarSplit.combine
      chunkIntervals079
      chunkIntervals080))

end Conjectures.Erdos272.Middle.StarEntries.Cert
