module

public import LeanNext.ADJointHigh
public import LeanNext.ADJointBoard88
public import LeanNext.ADJointBoard89
public import LeanNext.ADJointWindows
public import LeanNext.MiddleBridge

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
The two common interval bounds suffice on boards 88 to 93. No uniform
maximum or discount scan over those charts is required here. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointCut
open WorstPoint ADCommonData ADJointNumbers

variable {F : Family} {W Y : Block} {n : ℕ} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 88 ≤ n) (hu : n ≤ 93)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_cases high : 90 ≤ n
  · exact ADJointHigh.bound w r hk high hu one mid ADJointData.valid
  refine ADJointLower.bound w r hk (by omega) (by omega) one mid ADJointData.valid ?_
  intro h lo top
  rcases (show n = 88 ∨ n = 89 by omega) with rfl|rfl
  · exact rows88 lo top
  exact rows89 lo top

theorem triples (hn : 88 ≤ n) (hu : n ≤ 93) (one : ADCommonPrice.Ready chart98 98)
    (mid : ADCommonPrice.Ready chart49 49) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu one mid
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADJointCut
