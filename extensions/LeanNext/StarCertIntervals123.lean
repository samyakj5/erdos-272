module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [123,126). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals123 : StarSplit.Pass (StarIntervalTable.row N table) 123 124 := by
  have h : StarIntervalTable.checks N table 123 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals124 : StarSplit.Pass (StarIntervalTable.row N table) 124 125 := by
  have h : StarIntervalTable.checks N table 124 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals125 : StarSplit.Pass (StarIntervalTable.row N table) 125 126 := by
  have h : StarIntervalTable.checks N table 125 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals123 : StarSplit.Pass (StarIntervalTable.row N table) 123 126 :=
  (StarSplit.combine
    chunkIntervals123
    (StarSplit.combine
      chunkIntervals124
      chunkIntervals125))

end Conjectures.Erdos272.Middle.StarEntries.Cert
