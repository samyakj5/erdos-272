module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [75,78). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals075 : StarSplit.Pass (StarIntervalTable.row N table) 75 76 := by
  have h : StarIntervalTable.checks N table 75 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals076 : StarSplit.Pass (StarIntervalTable.row N table) 76 77 := by
  have h : StarIntervalTable.checks N table 76 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals077 : StarSplit.Pass (StarIntervalTable.row N table) 77 78 := by
  have h : StarIntervalTable.checks N table 77 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals075 : StarSplit.Pass (StarIntervalTable.row N table) 75 78 :=
  (StarSplit.combine
    chunkIntervals075
    (StarSplit.combine
      chunkIntervals076
      chunkIntervals077))

end Conjectures.Erdos272.Middle.StarEntries.Cert
