module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [69,72). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals069 : StarSplit.Pass (StarIntervalTable.row N table) 69 70 := by
  have h : StarIntervalTable.checks N table 69 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals070 : StarSplit.Pass (StarIntervalTable.row N table) 70 71 := by
  have h : StarIntervalTable.checks N table 70 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals071 : StarSplit.Pass (StarIntervalTable.row N table) 71 72 := by
  have h : StarIntervalTable.checks N table 71 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals069 : StarSplit.Pass (StarIntervalTable.row N table) 69 72 :=
  (StarSplit.combine
    chunkIntervals069
    (StarSplit.combine
      chunkIntervals070
      chunkIntervals071))

end Conjectures.Erdos272.Middle.StarEntries.Cert
