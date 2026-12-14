module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [108,111). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals108 : StarSplit.Pass (StarIntervalTable.row N table) 108 109 := by
  have h : StarIntervalTable.checks N table 108 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals109 : StarSplit.Pass (StarIntervalTable.row N table) 109 110 := by
  have h : StarIntervalTable.checks N table 109 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals110 : StarSplit.Pass (StarIntervalTable.row N table) 110 111 := by
  have h : StarIntervalTable.checks N table 110 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals108 : StarSplit.Pass (StarIntervalTable.row N table) 108 111 :=
  (StarSplit.combine
    chunkIntervals108
    (StarSplit.combine
      chunkIntervals109
      chunkIntervals110))

end Conjectures.Erdos272.Middle.StarEntries.Cert
