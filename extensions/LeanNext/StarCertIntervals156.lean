module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [156,159). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals156 : StarSplit.Pass (StarIntervalTable.row N table) 156 157 := by
  have h : StarIntervalTable.checks N table 156 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals157 : StarSplit.Pass (StarIntervalTable.row N table) 157 158 := by
  have h : StarIntervalTable.checks N table 157 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals158 : StarSplit.Pass (StarIntervalTable.row N table) 158 159 := by
  have h : StarIntervalTable.checks N table 158 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals156 : StarSplit.Pass (StarIntervalTable.row N table) 156 159 :=
  (StarSplit.combine
    chunkIntervals156
    (StarSplit.combine
      chunkIntervals157
      chunkIntervals158))

end Conjectures.Erdos272.Middle.StarEntries.Cert
