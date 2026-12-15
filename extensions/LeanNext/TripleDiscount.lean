module

public import LeanNext.TripleOrdinary

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
These integer combinations retain the full ordinary deficit. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleDiscount
open WorstPoint
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {n : ℕ}

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private def weight72 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1429 else
  if d = 6 then 0 else
  if d = 7 then 3793 else
  if d = 8 then 3750 else
  if d = 9 then 7333 else
  if d = 10 then 2667 else
  if d = 14 then 1897 else
  if d = 18 then 7333 else
  if d = 20 then 8857 else
  if d = 22 then 6667 else
  if d = 24 then 5000 else
  10000

private theorem paid72 : TripleOrdinary.pass 72 10000 110026 weight72 := by decide +kernel

private def weight73 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1429 else
  if d = 6 then 0 else
  if d = 7 then 3793 else
  if d = 8 then 3000 else
  if d = 9 then 5789 else
  if d = 10 then 2667 else
  if d = 12 then 5667 else
  if d = 14 then 1897 else
  if d = 18 then 3474 else
  if d = 20 then 8857 else
  if d = 22 then 6667 else
  if d = 24 then 3667 else
  10000

private theorem paid73 : TripleOrdinary.pass 73 10000 110026 weight73 := by decide +kernel

private theorem paid74 : TripleOrdinary.pass 74 10000 110026 weight73 := by decide +kernel

private theorem paid75 : TripleOrdinary.pass 75 10000 110026 weight73 := by decide +kernel

private def weight76 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 980 else
  if d = 6 then 0 else
  if d = 7 then 4138 else
  if d = 8 then 3500 else
  if d = 9 then 6316 else
  if d = 10 then 4069 else
  if d = 12 then 6333 else
  if d = 14 then 2069 else
  if d = 15 then 8995 else
  if d = 18 then 3789 else
  if d = 24 then 2333 else
  if d = 30 then 0 else
  10000

private theorem paid76 : TripleOrdinary.pass 76 10000 120004 weight76 := by decide +kernel

private theorem paid77 : TripleOrdinary.pass 77 10000 120004 weight76 := by decide +kernel

private def weight78 (d : ℕ) : ℕ :=
  if d < 4 then 0 else
  if d = 4 then 62 else
  if d = 5 then 1429 else
  if d = 6 then 0 else
  if d = 7 then 4286 else
  if d = 8 then 4775 else
  if d = 9 then 7895 else
  if d = 10 then 4667 else
  if d = 12 then 7789 else
  if d = 14 then 2679 else
  if d = 18 then 4737 else
  if d = 24 then 0 else
  if d = 30 then 5143 else
  10000

private theorem paid78 : TripleOrdinary.pass 78 10000 150029 weight78 := by decide +kernel

private theorem paid79 : TripleOrdinary.pass 79 10000 150029 weight78 := by decide +kernel

private def weight80 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 3 else
  if d = 8 then 4 else
  if d = 9 then 6 else
  if d = 10 then 4 else
  if d = 12 then 6 else
  if d = 14 then 2 else
  if d = 18 then 4 else
  if d = 24 then 0 else
  if d = 30 then 4 else
  8

private theorem paid80 : TripleOrdinary.pass 80 8 120 weight80 := by decide +kernel

private def weight81 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1250 else
  if d = 6 then 0 else
  if d = 7 then 4286 else
  if d = 8 then 2800 else
  if d = 9 then 7895 else
  if d = 10 then 2917 else
  if d = 12 then 8333 else
  if d = 14 then 2679 else
  if d = 18 then 4737 else
  if d = 20 then 8417 else
  if d = 24 then 6333 else
  10000

private theorem paid81 : TripleOrdinary.pass 81 10000 150012 weight81 := by decide +kernel

private def weight82 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1250 else
  if d = 6 then 0 else
  if d = 7 then 4286 else
  if d = 8 then 2800 else
  if d = 9 then 6250 else
  if d = 10 then 2917 else
  if d = 12 then 7500 else
  if d = 14 then 2679 else
  if d = 18 then 5000 else
  if d = 20 then 8417 else
  if d = 24 then 8833 else
  10000

private theorem paid82 : TripleOrdinary.pass 82 10000 150012 weight82 := by decide +kernel

end

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 72 ≤ n) (hu : n ≤ 82)
    (hc : TripleOrdinary.Combined n F) : F.card ≤ szabo n := by
  have values : n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ n = 81 ∨ n = 82 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid72
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid73
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid74
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid75
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid76
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid77
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid78
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid79
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid80
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid81
  · exact TripleOrdinary.from_test w r hh hk (by decide) hc paid82

end
end Conjectures.Erdos272.Middle.TripleDiscount
