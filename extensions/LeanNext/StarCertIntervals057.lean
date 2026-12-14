module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [57,60). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals057 : StarSplit.Pass (StarIntervalTable.row N table) 57 58 := by
  have h : StarIntervalTable.checks N table 57 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals058 : StarSplit.Pass (StarIntervalTable.row N table) 58 59 := by
  have h : StarIntervalTable.checks N table 58 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals059 : StarSplit.Pass (StarIntervalTable.row N table) 59 60 := by
  have h : StarIntervalTable.checks N table 59 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals057 : StarSplit.Pass (StarIntervalTable.row N table) 57 60 :=
  (StarSplit.combine
    chunkIntervals057
    (StarSplit.combine
      chunkIntervals058
      chunkIntervals059))

end Conjectures.Erdos272.Middle.StarEntries.Cert
