module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [159,162). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals159 : StarSplit.Pass (StarIntervalTable.row N table) 159 160 := by
  have h : StarIntervalTable.checks N table 159 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals160 : StarSplit.Pass (StarIntervalTable.row N table) 160 161 := by
  have h : StarIntervalTable.checks N table 160 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals161 : StarSplit.Pass (StarIntervalTable.row N table) 161 162 := by
  have h : StarIntervalTable.checks N table 161 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals159 : StarSplit.Pass (StarIntervalTable.row N table) 159 162 :=
  (StarSplit.combine
    chunkIntervals159
    (StarSplit.combine
      chunkIntervals160
      chunkIntervals161))

end Conjectures.Erdos272.Middle.StarEntries.Cert
