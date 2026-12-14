module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [18,21). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals018 : StarSplit.Pass (StarIntervalTable.row N table) 18 19 := by
  have h : StarIntervalTable.checks N table 18 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals019 : StarSplit.Pass (StarIntervalTable.row N table) 19 20 := by
  have h : StarIntervalTable.checks N table 19 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem chunkIntervals020 : StarSplit.Pass (StarIntervalTable.row N table) 20 21 := by
  have h : StarIntervalTable.checks N table 20 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals018 : StarSplit.Pass (StarIntervalTable.row N table) 18 21 :=
  (StarSplit.combine
    chunkIntervals018
    (StarSplit.combine
      chunkIntervals019
      chunkIntervals020))

end Conjectures.Erdos272.Middle.StarEntries.Cert
