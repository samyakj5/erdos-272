module

public import LeanNext.LargeHeightPrimeFastAll
public import LeanNext.LargeHeightFastAll

/-!
Proposition lg:high of paper/tex/large.tex. Combine the first and
second rate tables with the step-two coverage improvement.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightFastComplete
open WorstPoint
open LargeHeightShortTable (floorHeight)
open LargeHeightPrimeTable (threshold mark)

variable {F : Family} {W Y : Block} {c x : ℤ} {n k h : ℕ}

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hm : floorHeight n ≤ W.card)
    (hk : threshold n W.card ≤ Y.card) (top : W.card ≤ 1+n/2) :
    F.card ≤ szabo n :=
  LargeHeightPrimeTable.from_row w r hn hu hm hk top
    (LargeHeightFastAll.checked hn hu) (LargeHeightPrimeFastAll.checked hn hu)

def limit (k : ℕ) :=
  if 10 ≤ k then 22 else if 9 ≤ k then 24 else if 8 ≤ k then 30
  else if 7 ≤ k then 32 else if 6 ≤ k then 35 else 38

set_option maxHeartbeats 3000000 in
theorem covers (n : ℕ) (hk : 4 ≤ k) (high : limit k ≤ h) :
    floorHeight n ≤ h ∧ threshold n h ≤ k := by
  have low : 22 ≤ h ∧ (h < 38 → 6 ≤ k) ∧ (h < 35 → 7 ≤ k) ∧
      (h < 32 → 8 ≤ k) ∧ (h < 30 → 9 ≤ k) ∧ (h < 24 → 10 ≤ k) := by
    unfold limit at high
    split_ifs at high <;> omega
  constructor
  · unfold floorHeight
    split_ifs <;> omega
  unfold threshold
  refine (min_le_right ..).trans ?_
  rw [mark,ite_eq_right (show ¬ h < 18 by omega)]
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

end Conjectures.Erdos272.Middle.LargeHeightFastComplete
