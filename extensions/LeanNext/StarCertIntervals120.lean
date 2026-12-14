module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [120,123). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals120 : StarSplit.Pass (StarIntervalTable.row N table) 120 121 := by
  have h : StarIntervalTable.checks N table 120 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals121 : StarSplit.Pass (StarIntervalTable.row N table) 121 122 := by
  have h : StarIntervalTable.checks N table 121 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals122 : StarSplit.Pass (StarIntervalTable.row N table) 122 123 := by
  have h : StarIntervalTable.checks N table 122 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals120 : StarSplit.Pass (StarIntervalTable.row N table) 120 123 :=
  (StarSplit.combine
    chunkIntervals120
    (StarSplit.combine
      chunkIntervals121
      chunkIntervals122))

end Conjectures.Erdos272.Middle.StarEntries.Cert
