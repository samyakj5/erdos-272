module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [126,129). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals126 : StarSplit.Pass (StarIntervalTable.row N table) 126 127 := by
  have h : StarIntervalTable.checks N table 126 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals127 : StarSplit.Pass (StarIntervalTable.row N table) 127 128 := by
  have h : StarIntervalTable.checks N table 127 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals128 : StarSplit.Pass (StarIntervalTable.row N table) 128 129 := by
  have h : StarIntervalTable.checks N table 128 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals126 : StarSplit.Pass (StarIntervalTable.row N table) 126 129 :=
  (StarSplit.combine
    chunkIntervals126
    (StarSplit.combine
      chunkIntervals127
      chunkIntervals128))

end Conjectures.Erdos272.Middle.StarEntries.Cert
