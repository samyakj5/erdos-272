module

public import LeanNext.StarEntries

/-! paper/tex/pairs.tex, (eq:pairs-window). Checks for intervals on [174,175). -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Conjectures.Erdos272.Middle.StarEntries.Cert

theorem chunkIntervals174 : StarSplit.Pass (StarIntervalTable.row N table) 174 175 := by
  have h : StarIntervalTable.checks N table 174 1 = true := by decide +kernel
  exact fun _ hl hu => StarIntervalTable.checked h hl hu

theorem partIntervals174 : StarSplit.Pass (StarIntervalTable.row N table) 174 175 :=
  chunkIntervals174

end Conjectures.Erdos272.Middle.StarEntries.Cert
