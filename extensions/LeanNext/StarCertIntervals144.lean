module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [144,147). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals144 : StarSplit.Pass (StarIntervalTable.row N table) 144 145 := by
  have h : StarIntervalTable.checks N table 144 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals145 : StarSplit.Pass (StarIntervalTable.row N table) 145 146 := by
  have h : StarIntervalTable.checks N table 145 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals146 : StarSplit.Pass (StarIntervalTable.row N table) 146 147 := by
  have h : StarIntervalTable.checks N table 146 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals144 : StarSplit.Pass (StarIntervalTable.row N table) 144 147 :=
  (StarSplit.combine
    chunkIntervals144
    (StarSplit.combine
      chunkIntervals145
      chunkIntervals146))

end Conjectures.Erdos272.Middle.StarEntries.Cert
