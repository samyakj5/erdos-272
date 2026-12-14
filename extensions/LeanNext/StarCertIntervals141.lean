module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [141,144). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals141 : StarSplit.Pass (StarIntervalTable.row N table) 141 142 := by
  have h : StarIntervalTable.checks N table 141 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals142 : StarSplit.Pass (StarIntervalTable.row N table) 142 143 := by
  have h : StarIntervalTable.checks N table 142 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals143 : StarSplit.Pass (StarIntervalTable.row N table) 143 144 := by
  have h : StarIntervalTable.checks N table 143 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals141 : StarSplit.Pass (StarIntervalTable.row N table) 141 144 :=
  (StarSplit.combine
    chunkIntervals141
    (StarSplit.combine
      chunkIntervals142
      chunkIntervals143))

end Conjectures.Erdos272.Middle.StarEntries.Cert
