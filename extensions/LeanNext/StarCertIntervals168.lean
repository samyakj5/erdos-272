module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [168,171). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals168 : StarSplit.Pass (StarIntervalTable.row N table) 168 169 := by
  have h : StarIntervalTable.checks N table 168 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals169 : StarSplit.Pass (StarIntervalTable.row N table) 169 170 := by
  have h : StarIntervalTable.checks N table 169 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals170 : StarSplit.Pass (StarIntervalTable.row N table) 170 171 := by
  have h : StarIntervalTable.checks N table 170 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals168 : StarSplit.Pass (StarIntervalTable.row N table) 168 171 :=
  (StarSplit.combine
    chunkIntervals168
    (StarSplit.combine
      chunkIntervals169
      chunkIntervals170))

end Conjectures.Erdos272.Middle.StarEntries.Cert
