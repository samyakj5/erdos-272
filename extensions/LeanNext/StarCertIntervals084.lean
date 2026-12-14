module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [84,87). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals084 : StarSplit.Pass (StarIntervalTable.row N table) 84 85 := by
  have h : StarIntervalTable.checks N table 84 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals085 : StarSplit.Pass (StarIntervalTable.row N table) 85 86 := by
  have h : StarIntervalTable.checks N table 85 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals086 : StarSplit.Pass (StarIntervalTable.row N table) 86 87 := by
  have h : StarIntervalTable.checks N table 86 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals084 : StarSplit.Pass (StarIntervalTable.row N table) 84 87 :=
  (StarSplit.combine
    chunkIntervals084
    (StarSplit.combine
      chunkIntervals085
      chunkIntervals086))

end Conjectures.Erdos272.Middle.StarEntries.Cert
