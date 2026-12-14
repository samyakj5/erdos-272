module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [30,33). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals030 : StarSplit.Pass (StarIntervalTable.row N table) 30 31 := by
  have h : StarIntervalTable.checks N table 30 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals031 : StarSplit.Pass (StarIntervalTable.row N table) 31 32 := by
  have h : StarIntervalTable.checks N table 31 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals032 : StarSplit.Pass (StarIntervalTable.row N table) 32 33 := by
  have h : StarIntervalTable.checks N table 32 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals030 : StarSplit.Pass (StarIntervalTable.row N table) 30 33 :=
  (StarSplit.combine
    chunkIntervals030
    (StarSplit.combine
      chunkIntervals031
      chunkIntervals032))

end Conjectures.Erdos272.Middle.StarEntries.Cert
