module

public import LeanNext.TripleCases
public import LeanNext.TripleJoin

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
The first three steps pay for the central contacts. The finite
weights cover the remaining steps on 60 and 62 to 71. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleSixty
open WorstPoint
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {n : ℕ}

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private def weight60 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 3 else
  if d = 8 then 2 else
  if d = 9 then 5 else
  if d = 10 then 2 else
  if d = 11 then 7 else
  if d = 14 then 2 else
  if d = 18 then 3 else
  if d = 24 then 0 else
  8

private theorem paid60 : TripleReserve.pass 60 3 (2*60-15) 8 58 weight60 := by decide +kernel

private def weight62 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 5 else
  if d = 8 then 5 else
  if d = 9 then 9 else
  if d = 10 then 3 else
  if d = 12 then 8 else
  if d = 14 then 3 else
  if d = 18 then 6 else
  if d = 24 then 0 else
  if d = 30 then 9 else
  12

private theorem paid62 : TripleReserve.pass 62 3 (2*62-15) 12 99 weight62 := by decide +kernel

private def weight63 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 2 else
  if d = 8 then 2 else
  if d = 9 then 3 else
  if d = 10 then 1 else
  if d = 12 then 3 else
  if d = 14 then 1 else
  if d = 18 then 2 else
  if d = 24 then 0 else
  if d = 30 then 3 else
  4

private theorem paid63 : TripleReserve.pass 63 3 (2*63-15) 4 38 weight63 := by decide +kernel

private def weight64 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 2 else
  if d = 9 then 2 else
  if d = 10 then 1 else
  if d = 12 then 3 else
  if d = 14 then 1 else
  if d = 18 then 2 else
  if d = 24 then 0 else
  if d = 30 then 3 else
  4

private theorem paid64 : TripleReserve.pass 64 3 (2*64-15) 4 36 weight64 := by decide +kernel

private def weight65 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 3 else
  if d = 8 then 2 else
  if d = 9 then 4 else
  if d = 10 then 2 else
  if d = 12 then 7 else
  if d = 14 then 3 else
  if d = 18 then 4 else
  if d = 24 then 1 else
  if d = 30 then 6 else
  8

private theorem paid65 : TripleReserve.pass 65 3 (2*65-15) 8 75 weight65 := by decide +kernel

private def weight66 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 0 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 14 then 1 else
  if d = 18 then 1 else
  if d = 24 then 0 else
  if d = 30 then 1 else
  2

private theorem paid66 : TripleReserve.pass 66 3 (2*66-15) 2 25 weight66 := by decide +kernel

private def weight67 (d : ℕ) : ℕ :=
  if d < 5 then 0 else
  if d = 5 then 1 else
  if d = 6 then 0 else
  if d = 7 then 2 else
  if d = 8 then 2 else
  if d = 9 then 3 else
  if d = 10 then 1 else
  if d = 14 then 1 else
  if d = 18 then 3 else
  if d = 22 then 3 else
  if d = 24 then 2 else
  4

private theorem paid67 : TripleReserve.pass 67 3 (2*67-15) 4 56 weight67 := by decide +kernel

private def weight68 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 14 then 1 else
  if d = 18 then 1 else
  if d = 22 then 1 else
  if d = 24 then 1 else
  2

private theorem paid68 : TripleReserve.pass 68 3 (2*68-15) 2 26 weight68 := by decide +kernel

private def weight69 (d : ℕ) : ℕ :=
  if d < 7 then 0 else
  if d = 7 then 1 else
  if d = 8 then 1 else
  if d = 9 then 1 else
  if d = 10 then 1 else
  if d = 14 then 1 else
  if d = 18 then 1 else
  if d = 22 then 1 else
  if d = 24 then 1 else
  2

private theorem paid69 : TripleReserve.pass 69 3 (2*69-15) 2 26 weight69 := by decide +kernel

private def weight70 (d : ℕ) : ℕ :=
  if d < 9 then 0 else
  if d = 10 then 0 else
  if d = 14 then 0 else
  1

private theorem paid70 : TripleReserve.pass 70 3 (2*70-15) 1 15 weight70 := by decide +kernel

private def weight71 (d : ℕ) : ℕ :=
  if d < 9 then 0 else
  if d = 10 then 0 else
  if d = 14 then 0 else
  1

private theorem paid71 : TripleReserve.pass 71 3 (2*71-15) 1 15 weight71 := by decide +kernel

end

theorem small (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 60 ≤ n) (hu : n ≤ 71) (skip : n ≠ 61) :
    F.card ≤ szabo n := by
  have hc := TripleCases.standard w r hh hk (by omega) hu
  have values : n = 60 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid60
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid62
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid63
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid64
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid65
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid66
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid67
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid68
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid69
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid70
  · exact TripleReserve.from_test w r hh hk (by decide) hc paid71

theorem equal_three (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 62 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases high : 72 ≤ n
  · exact TripleJoin.equal_three w r hh hk high hu
  exact small w r hh hk (by omega) (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.TripleSixty
