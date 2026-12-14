module

public import Conjectures.Erdos272.MillDominantClipTree

/-! Kernel verification of the clipped fees for boards of size up to 1,999. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

namespace SharpClip

variable {L K j i k w A C m V W : ℕ}

def rate (t : ℕ) : ℕ :=
  if t ≤ 3 then 32 else if t ≤ 4 then 37 else if t ≤ 5 then 40
  else if t ≤ 6 then 43 else if t ≤ 7 then 46 else 47

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem checked1999 : walk 1999 rate 9 14 2 1 1 [] = true := by decide +kernel

theorem total1999 (hu : n ≤ 1999) (ht : t ≤ 8)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    (∑ S ∈ G, clipped t S) ≤ n + rate t*t := by
  by_cases he : G.Nonempty
  · obtain ⟨S,hs⟩ := he
    have hx' := hb hs (hx hs)
    have hy' := hb hs (hy hs)
    have hg : (y-x).natAbs ≤ n := by
      have := mem_board.mp hx'
      have := mem_board.mp hy'
      omega
    have h1 := clipped_fee hf hb hx hy hne hx' hy' t
    have h2 := checked_bound checked1999 hg hu (show t < 9 by omega)
    exact h1.trans (Nat.add_le_add_left h2 _)
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  omega

end SharpClip

end PairRay


end
end Conjectures.Erdos272
