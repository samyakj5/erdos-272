module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [150,153). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals150 : StarSplit.Pass (StarIntervalTable.row N table) 150 151 := by
  have h : StarIntervalTable.checks N table 150 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals151 : StarSplit.Pass (StarIntervalTable.row N table) 151 152 := by
  have h : StarIntervalTable.checks N table 151 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals152 : StarSplit.Pass (StarIntervalTable.row N table) 152 153 := by
  have h : StarIntervalTable.checks N table 152 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals150 : StarSplit.Pass (StarIntervalTable.row N table) 150 153 :=
  (StarSplit.combine
    chunkIntervals150
    (StarSplit.combine
      chunkIntervals151
      chunkIntervals152))

end Conjectures.Erdos272.Middle.StarEntries.Cert
