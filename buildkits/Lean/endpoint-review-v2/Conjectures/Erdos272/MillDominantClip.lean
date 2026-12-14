module

public import Conjectures.Erdos272.MillDominantClipChecks

/-! Clipped mass through any fixed pair on boards up to 1,999. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
variable {x y : ℤ} {n t : ℕ} {G : Family}

theorem clipped1999 (hu : n ≤ 1999) (ht : t ≤ 8)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 47*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 47 := by unfold SharpClip.rate; split_ifs <;> omega
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

theorem clipped1999_seven (hu : n ≤ 1999) (ht : t ≤ 7)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 46*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 46 := by unfold SharpClip.rate; split_ifs <;> omega
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

theorem clipped1999_six (hu : n ≤ 1999) (ht : t ≤ 6)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 43*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 43 := by unfold SharpClip.rate; split_ifs <;> omega
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

theorem clipped1999_five (hu : n ≤ 1999) (ht : t ≤ 5)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 40*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 40 := by unfold SharpClip.rate; split_ifs <;> omega
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

theorem clipped1999_four (hu : n ≤ 1999) (ht : t ≤ 4)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 37*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 37 := by unfold SharpClip.rate; split_ifs <;> omega
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

theorem clipped1999_three (hu : n ≤ 1999) (ht : t ≤ 3)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + 32*t := by
  have hv := SharpClip.total1999 hu (show t ≤ 8 by omega) hf hb hx hy hne
  have he : SharpClip.rate t ≤ 32 := by simp [SharpClip.rate,ht]
  exact hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t he) _)

end PairRay


end
end Conjectures.Erdos272
