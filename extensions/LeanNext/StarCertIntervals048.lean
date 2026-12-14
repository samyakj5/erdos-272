module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [48,51). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals048 : StarSplit.Pass (StarIntervalTable.row N table) 48 49 := by
  have h : StarIntervalTable.checks N table 48 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals049 : StarSplit.Pass (StarIntervalTable.row N table) 49 50 := by
  have h : StarIntervalTable.checks N table 49 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals050 : StarSplit.Pass (StarIntervalTable.row N table) 50 51 := by
  have h : StarIntervalTable.checks N table 50 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals048 : StarSplit.Pass (StarIntervalTable.row N table) 48 51 :=
  (StarSplit.combine
    chunkIntervals048
    (StarSplit.combine
      chunkIntervals049
      chunkIntervals050))

end Conjectures.Erdos272.Middle.StarEntries.Cert
