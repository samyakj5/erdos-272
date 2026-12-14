module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [87,90). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals087 : StarSplit.Pass (StarIntervalTable.row N table) 87 88 := by
  have h : StarIntervalTable.checks N table 87 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals088 : StarSplit.Pass (StarIntervalTable.row N table) 88 89 := by
  have h : StarIntervalTable.checks N table 88 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals089 : StarSplit.Pass (StarIntervalTable.row N table) 89 90 := by
  have h : StarIntervalTable.checks N table 89 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals087 : StarSplit.Pass (StarIntervalTable.row N table) 87 90 :=
  (StarSplit.combine
    chunkIntervals087
    (StarSplit.combine
      chunkIntervals088
      chunkIntervals089))

end Conjectures.Erdos272.Middle.StarEntries.Cert
