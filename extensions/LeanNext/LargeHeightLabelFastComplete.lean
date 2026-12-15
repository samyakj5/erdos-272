module

public import LeanNext.LargeHeightLabelAll
public import LeanNext.LargeHeightFastComplete

/-!
Proposition lg:high, paper/tex/large.tex. The primitive-pair bound and
the two-grid test together give this second descent of the height.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLabelFastComplete
open WorstPoint LargeHeightLabelTable
open StarIntervalTable (scan_block)

variable {F : Family} {W Y : Block} {c x : ℤ} {n k h : ℕ}

def threshold (n h : ℕ) := min (LargeHeightPrimeTable.threshold n h) (mark n h)

set_option maxHeartbeats 3000000 in
theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (hk : threshold n W.card ≤ Y.card) (top : W.card ≤ 1+n/2) :
    F.card ≤ szabo n := by
  have start : LargeHeightShortTable.floorHeight n ≤ W.card :=
    (le_max_left ..).trans hm
  by_cases old : LargeHeightPrimeTable.threshold n W.card ≤ Y.card
  · exact LargeHeightFastComplete.bound w r hn hu start old top
  have enough : mark n W.card ≤ Y.card := by unfold threshold at hk; omega
  have limit : W.card ≤ 37 := by
    by_contra! big
    have eq : mark n W.card = 4 := by
      rw [mark]
      by_cases lt0 : n < 114
      · rw [ite_eq_left lt0]
        split_ifs <;> omega
      rw [ite_eq_right lt0]
      by_cases lt1 : n < 140
      · rw [ite_eq_left lt1]
        split_ifs <;> omega
      rw [ite_eq_right lt1]
      by_cases lt2 : n < 160
      · rw [ite_eq_left lt2]
        split_ifs <;> omega
      rw [ite_eq_right lt2]
      by_cases lt3 : n < 175
      · rw [ite_eq_left lt3]
        split_ifs <;> omega
      rw [ite_eq_right lt3]
      by_cases lt4 : n < 200
      · rw [ite_eq_left lt4]
        split_ifs <;> omega
      rw [ite_eq_right lt4]
      by_cases lt5 : n < 225
      · rw [ite_eq_left lt5]
        split_ifs <;> omega
      rw [ite_eq_right lt5]
      by_cases lt6 : n < 250
      · rw [ite_eq_left lt6]
        split_ifs <;> omega
      rw [ite_eq_right lt6]
      by_cases lt7 : n < 275
      · rw [ite_eq_left lt7]
        split_ifs <;> omega
      rw [ite_eq_right lt7]
      split_ifs <;> omega
    have low : 4 ≤ Y.card := eq ▸ enough
    exact old (LargeHeightFastComplete.covers (h := W.card) n low (by
      unfold LargeHeightFastComplete.limit
      split_ifs <;> omega)).2
  have above : 17 ≤ W.card ∧ 4+(n-92)/12 < W.card := by
    unfold LargeHeightShortTable.floorHeight at start
    split_ifs at start <;> omega
  have passed := scan_block (f := trial n) (start := floorHeight n)
    (len := 38-floorHeight n) (i := W.card) (LargeHeightLabelAll.checked hn hu) hm (by omega)
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact cover w hr r hn hu above.1 limit above.2 enough old passed
  have rev := cover (UnequalCentre.reverse_witness w) hr (UnequalCentre.reverse_second r n)
    hn hu (by simpa using above.1) (by simpa using limit) (by simpa using above.2)
    (by simpa using enough) (by simpa using old) (by simpa using passed)
  rwa [reflect_card] at rev

def limit (k : ℕ) :=
  if 9 ≤ k then 22 else if 8 ≤ k then 28 else if 7 ≤ k then 31
  else if 6 ≤ k then 33 else if 5 ≤ k then 36 else 37

set_option maxHeartbeats 3000000 in
theorem covers (n : ℕ) (hk : 4 ≤ k) (high : limit k ≤ h) :
    floorHeight n ≤ h ∧ threshold n h ≤ k := by
  have low : 22 ≤ h ∧ (h < 37 → 5 ≤ k) ∧ (h < 36 → 6 ≤ k) ∧
      (h < 33 → 7 ≤ k) ∧ (h < 31 → 8 ≤ k) ∧ (h < 28 → 9 ≤ k) := by
    unfold limit at high
    split_ifs at high <;> omega
  constructor
  · rw [floorHeight]
    refine max_le ?_ ?_
    · unfold LargeHeightShortTable.floorHeight
      split_ifs <;> omega
    split_ifs <;> omega
  unfold threshold
  refine (min_le_right ..).trans ?_
  rw [mark]
  by_cases lt0 : n < 114
  · rw [ite_eq_left lt0]
    split_ifs <;> omega
  rw [ite_eq_right lt0]
  by_cases lt1 : n < 140
  · rw [ite_eq_left lt1]
    split_ifs <;> omega
  rw [ite_eq_right lt1]
  by_cases lt2 : n < 160
  · rw [ite_eq_left lt2]
    split_ifs <;> omega
  rw [ite_eq_right lt2]
  by_cases lt3 : n < 175
  · rw [ite_eq_left lt3]
    split_ifs <;> omega
  rw [ite_eq_right lt3]
  by_cases lt4 : n < 200
  · rw [ite_eq_left lt4]
    split_ifs <;> omega
  rw [ite_eq_right lt4]
  by_cases lt5 : n < 225
  · rw [ite_eq_left lt5]
    split_ifs <;> omega
  rw [ite_eq_right lt5]
  by_cases lt6 : n < 250
  · rw [ite_eq_left lt6]
    split_ifs <;> omega
  rw [ite_eq_right lt6]
  by_cases lt7 : n < 275
  · rw [ite_eq_left lt7]
    split_ifs <;> omega
  rw [ite_eq_right lt7]
  split_ifs <;> omega

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : 4 ≤ Y.card)
    (hm : limit Y.card ≤ W.card) (top : W.card ≤ 1+n/2) :
    F.card ≤ szabo n := by
  obtain ⟨low,enough⟩ := covers n hk hm
  exact bound w r hn hu low enough top

end Conjectures.Erdos272.Middle.LargeHeightLabelFastComplete
