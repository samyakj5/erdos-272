module

public import Conjectures.Erdos272.ThreeThousand

/-! Clipped fringes covering a pair on 2,000 through 2,199 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace PairRay
namespace ClipCalc

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem checked2199 : walk 2199 72 9 14 2 1 1 [] = true := by decide +kernel

end ClipCalc

theorem clipped2000 (hn : 2000 ≤ n) (hu : n ≤ 2199) (ht : t ≤ 8)
    (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    1000*(∑ S ∈ G, clipped t S) ≤ 1000*n + 36*t*n := by
  by_cases he : G.Nonempty
  · obtain ⟨S,hs⟩ := he
    have hx' := hb hs (hx hs)
    have hy' := hb hs (hy hs)
    have hg : (y-x).natAbs ≤ n := by
      have := mem_board.mp hx'
      have := mem_board.mp hy'
      omega
    have h1 := clipped_fee hf hb hx hy hne hx' hy' t
    have h2 := ClipCalc.checked_bound ClipCalc.checked2199 hg hu (show t < 9 by omega)
    nlinarith only [h1,h2,Nat.mul_le_mul_left t hn]
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  omega

end PairRay

open WorstPoint ShortBound ShortBound.Mid

theorem mill_pair (hn : 2000 ≤ n) (hM : n ≤ 2199) {v : ℕ} (he : 345*unit ≤ v*n) :
    PairCharge n t (unit+t*(if t ≤ 8 then 36000 else v)) := by
  split
  next ht =>
    intro G x y hf hb hx hy hne
    have h := PairRay.clipped2000 hn hM ht hf hb hx hy hne
    unfold unit
    nlinarith only [h]
  exact weak_pair (by omega) he


end
end Conjectures.Erdos272
