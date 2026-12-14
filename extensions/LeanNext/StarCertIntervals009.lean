module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [9,12). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals009 : StarSplit.Pass (StarIntervalTable.row N table) 9 10 := by
  have h : StarIntervalTable.checks N table 9 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals010 : StarSplit.Pass (StarIntervalTable.row N table) 10 11 := by
  have h : StarIntervalTable.checks N table 10 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals011 : StarSplit.Pass (StarIntervalTable.row N table) 11 12 := by
  have h : StarIntervalTable.checks N table 11 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals009 : StarSplit.Pass (StarIntervalTable.row N table) 9 12 :=
  (StarSplit.combine
    chunkIntervals009
    (StarSplit.combine
      chunkIntervals010
      chunkIntervals011))

end Conjectures.Erdos272.Middle.StarEntries.Cert
