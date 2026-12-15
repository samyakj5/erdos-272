module

public import LeanNext.TripleWeighted

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal. The coefficients
are integer witnesses for linear combinations of fixed-pair prices
and regular progression capacities. For each row the kernel checks
all step weights, all pair distances and the final comparison. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleCheap
open WorstPoint
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {n : ℕ}

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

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

private theorem paid80 : TripleWeighted.pass 80 8 120 weight80 := by decide +kernel

private def weight83 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 3 else
  if d = 8 then 2 else
  if d = 9 then 5 else
  if d = 10 then 2 else
  if d = 12 then 6 else
  if d = 14 then 2 else
  if d = 18 then 4 else
  if d = 20 then 7 else
  if d = 24 then 7 else
  8

private theorem paid83 : TripleWeighted.pass 83 8 120 weight83 := by decide +kernel

private def weight84 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 14 then 1 else
  if d = 18 then 1 else
  2

private theorem paid84 : TripleWeighted.pass 84 2 44 weight84 := by decide +kernel

private def weight85 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 4 else
  if d = 8 then 3 else
  if d = 9 then 7 else
  if d = 10 then 3 else
  if d = 12 then 6 else
  if d = 14 then 3 else
  if d = 18 then 6 else
  if d = 20 then 10 else
  if d = 36 then 8 else
  12

private theorem paid85 : TripleWeighted.pass 85 12 180 weight85 := by decide +kernel

private def weight86 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 2 else
  if d = 10 then 1 else
  if d = 12 then 2 else
  if d = 14 then 1 else
  if d = 18 then 2 else
  if d = 20 then 3 else
  if d = 36 then 3 else
  4

private theorem paid86 : TripleWeighted.pass 86 4 60 weight86 := by decide +kernel

private def weight87 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 3 else
  if d = 10 then 1 else
  if d = 12 then 2 else
  if d = 14 then 1 else
  if d = 18 then 2 else
  if d = 20 then 3 else
  if d = 36 then 3 else
  4

private theorem paid87 : TripleWeighted.pass 87 4 72 weight87 := by decide +kernel

private def weight88 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 12 then 1 else
  if d = 14 then 1 else
  if d = 18 then 1 else
  if d = 36 then 1 else
  2

private theorem paid88 : TripleWeighted.pass 88 2 47 weight88 := by decide +kernel

private def weight89 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 10 then 1 else
  if d = 12 then 1 else
  if d = 14 then 0 else
  if d = 18 then 1 else
  if d = 22 then 1 else
  if d = 24 then 1 else
  2

private theorem paid89 : TripleWeighted.pass 89 2 48 weight89 := by decide +kernel

private def weight90 (d : ℕ) : ℕ :=
  if d < 9 then 0 else
  if d = 10 then 0 else
  if d = 14 then 0 else
  1

private theorem paid90 : TripleWeighted.pass 90 1 26 weight90 := by decide +kernel

private def weight91 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 12 then 1 else
  if d = 14 then 0 else
  if d = 18 then 1 else
  if d = 24 then 1 else
  if d = 30 then 0 else
  2

private theorem paid91 : TripleWeighted.pass 91 2 46 weight91 := by decide +kernel

private theorem paid92 : TripleWeighted.pass 92 2 48 weight91 := by decide +kernel

private theorem paid93 : TripleWeighted.pass 93 2 48 weight91 := by decide +kernel

end

theorem small (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3)
    (range : n = 80 ∨ (83 ≤ n ∧ n ≤ 93)) : F.card ≤ szabo n := by
  have values : n = 80 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TripleWeighted.bound w r hh hk (by decide) paid80
  · exact TripleWeighted.bound w r hh hk (by decide) paid83
  · exact TripleWeighted.bound w r hh hk (by decide) paid84
  · exact TripleWeighted.bound w r hh hk (by decide) paid85
  · exact TripleWeighted.bound w r hh hk (by decide) paid86
  · exact TripleWeighted.bound w r hh hk (by decide) paid87
  · exact TripleWeighted.bound w r hh hk (by decide) paid88
  · exact TripleWeighted.bound w r hh hk (by decide) paid89
  · exact TripleWeighted.bound w r hh hk (by decide) paid90
  · exact TripleWeighted.bound w r hh hk (by decide) paid91
  · exact TripleWeighted.bound w r hh hk (by decide) paid92
  · exact TripleWeighted.bound w r hh hk (by decide) paid93

theorem equal_three (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 83 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases low : n ≤ 93
  · exact small w r hh hk (.inr ⟨hn,low⟩)
  exact TripleEnd.equal_three w r hh hk (by omega) hu

end
end Conjectures.Erdos272.Middle.TripleCheap
