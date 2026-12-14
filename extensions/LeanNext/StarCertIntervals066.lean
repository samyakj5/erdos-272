module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [66,69). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals066 : StarSplit.Pass (StarIntervalTable.row N table) 66 67 := by
  have h : StarIntervalTable.checks N table 66 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals067 : StarSplit.Pass (StarIntervalTable.row N table) 67 68 := by
  have h : StarIntervalTable.checks N table 67 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals068 : StarSplit.Pass (StarIntervalTable.row N table) 68 69 := by
  have h : StarIntervalTable.checks N table 68 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals066 : StarSplit.Pass (StarIntervalTable.row N table) 66 69 :=
  (StarSplit.combine
    chunkIntervals066
    (StarSplit.combine
      chunkIntervals067
      chunkIntervals068))

end Conjectures.Erdos272.Middle.StarEntries.Cert
