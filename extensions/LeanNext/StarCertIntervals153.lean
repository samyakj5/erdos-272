module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [153,156). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals153 : StarSplit.Pass (StarIntervalTable.row N table) 153 154 := by
  have h : StarIntervalTable.checks N table 153 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals154 : StarSplit.Pass (StarIntervalTable.row N table) 154 155 := by
  have h : StarIntervalTable.checks N table 154 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals155 : StarSplit.Pass (StarIntervalTable.row N table) 155 156 := by
  have h : StarIntervalTable.checks N table 155 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals153 : StarSplit.Pass (StarIntervalTable.row N table) 153 156 :=
  (StarSplit.combine
    chunkIntervals153
    (StarSplit.combine
      chunkIntervals154
      chunkIntervals155))

end Conjectures.Erdos272.Middle.StarEntries.Cert
