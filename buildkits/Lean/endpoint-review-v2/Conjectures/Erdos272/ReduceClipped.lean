module

public import Conjectures.Erdos272.ReduceClippedChecks

/-! The clipped fringe count through a fixed pair on boards of size 2,200 to 5,000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

theorem clipped2200 (hn : 2200 ≤ n) (hu : n ≤ 5000) (ht : t ≤ 8)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    1000*(∑ S ∈ G, clipped t S) ≤ 1000*n + 35*t*n := by
  by_cases he : G.Nonempty
  · obtain ⟨S,hs⟩ := he
    have hx' := hb hs (hx hs)
    have hy' := hb hs (hy hs)
    have hg : (y-x).natAbs ≤ n := by
      have := mem_board.mp hx'
      have := mem_board.mp hy'
      omega
    have h1 := clipped_fee hf hb hx hy hne hx' hy' t
    have h2 := ClipCalc.fee2200 hn hu hg ht
    omega
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  omega

end PairRay


end
end Conjectures.Erdos272
