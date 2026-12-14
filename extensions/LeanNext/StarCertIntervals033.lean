module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [33,36). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals033 : StarSplit.Pass (StarIntervalTable.row N table) 33 34 := by
  have h : StarIntervalTable.checks N table 33 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals034 : StarSplit.Pass (StarIntervalTable.row N table) 34 35 := by
  have h : StarIntervalTable.checks N table 34 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals035 : StarSplit.Pass (StarIntervalTable.row N table) 35 36 := by
  have h : StarIntervalTable.checks N table 35 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals033 : StarSplit.Pass (StarIntervalTable.row N table) 33 36 :=
  (StarSplit.combine
    chunkIntervals033
    (StarSplit.combine
      chunkIntervals034
      chunkIntervals035))

end Conjectures.Erdos272.Middle.StarEntries.Cert
