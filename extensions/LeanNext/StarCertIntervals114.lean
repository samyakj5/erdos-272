module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [114,117). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals114 : StarSplit.Pass (StarIntervalTable.row N table) 114 115 := by
  have h : StarIntervalTable.checks N table 114 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals115 : StarSplit.Pass (StarIntervalTable.row N table) 115 116 := by
  have h : StarIntervalTable.checks N table 115 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals116 : StarSplit.Pass (StarIntervalTable.row N table) 116 117 := by
  have h : StarIntervalTable.checks N table 116 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals114 : StarSplit.Pass (StarIntervalTable.row N table) 114 117 :=
  (StarSplit.combine
    chunkIntervals114
    (StarSplit.combine
      chunkIntervals115
      chunkIntervals116))

end Conjectures.Erdos272.Middle.StarEntries.Cert
