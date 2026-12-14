module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [63,66). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals063 : StarSplit.Pass (StarIntervalTable.row N table) 63 64 := by
  have h : StarIntervalTable.checks N table 63 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals064 : StarSplit.Pass (StarIntervalTable.row N table) 64 65 := by
  have h : StarIntervalTable.checks N table 64 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals065 : StarSplit.Pass (StarIntervalTable.row N table) 65 66 := by
  have h : StarIntervalTable.checks N table 65 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals063 : StarSplit.Pass (StarIntervalTable.row N table) 63 66 :=
  (StarSplit.combine
    chunkIntervals063
    (StarSplit.combine
      chunkIntervals064
      chunkIntervals065))

end Conjectures.Erdos272.Middle.StarEntries.Cert
