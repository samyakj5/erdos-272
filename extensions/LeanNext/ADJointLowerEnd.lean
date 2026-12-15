module

public import LeanNext.ADJointFinal
public import LeanNext.ADJointBridge82
public import LeanNext.ADClipTight
public import LeanNext.ADClipNine
public import LeanNext.ADClipEleven

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Join the anchor prices and the occupied-step calculations at 82 with
the larger boards where the second minimum is three. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointLowerEnd
open Finset WorstPoint ReserveGrid ADCommonData
open CoverGraph (Price avoidRows)
open ADJointBoard82 (saving)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n : ℕ} {c u : ℤ}

theorem price_ok (w : Witness F n c W) (hu : n ≤ 87) (hm : 6 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  split
  · exact ADClip87.cap w (by omega) hu
  split
  · exact ADClipNine.thirteen w (by omega) hu
  split
  · exact ADClipNine.twelve w (by omega) hu
  split
  · exact ADClipNine.ten w (by omega) hu
  split
  · exact ADClipNine.nine w (by omega) hu
  split
  · exact ADClipEleven.eight w (by omega) hu
  split
  · exact ADClipTight.seven w (by omega) hu
  exact ADClipPrime.five w hm

theorem board82 (w : Witness F 82 c W) (r : Second F c u Y) (hk : Y.card = 3) :
    F.card ≤ szabo 82 := by
  by_cases low : W.card ≤ 5
  · exact ADJointApply.small w r hk (by decide) (by decide) low
  have hm : 6 ≤ W.card := by omega
  rcases ReserveGrid.orientation w.good 82 c with hr|hr
  · exact ADJointBridge82.oriented w hr r hk hm ready98 ready49 (price_ok w (by decide) hm)
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected 82 W).card := by simpa using hm
  have done := ADJointBridge82.oriented rev hr (UnequalCentre.reverse_second r 82)
    (by simpa using hk) size ready98 ready49 (price_ok rev (by decide) size)
  rwa [reflect_card] at done

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 82 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases low : n = 82
  · subst n
    exact board82 w r hk
  exact ADJointFinal.bound w r hk (by omega) hu

theorem triples (hn : 82 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADJointLowerEnd
