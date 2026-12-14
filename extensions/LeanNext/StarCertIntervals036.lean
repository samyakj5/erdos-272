module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [36,39). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals036 : StarSplit.Pass (StarIntervalTable.row N table) 36 37 := by
  have h : StarIntervalTable.checks N table 36 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals037 : StarSplit.Pass (StarIntervalTable.row N table) 37 38 := by
  have h : StarIntervalTable.checks N table 37 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals038 : StarSplit.Pass (StarIntervalTable.row N table) 38 39 := by
  have h : StarIntervalTable.checks N table 38 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals036 : StarSplit.Pass (StarIntervalTable.row N table) 36 39 :=
  (StarSplit.combine
    chunkIntervals036
    (StarSplit.combine
      chunkIntervals037
      chunkIntervals038))

end Conjectures.Erdos272.Middle.StarEntries.Cert
