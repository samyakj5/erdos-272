module

public import Conjectures.Erdos272.ReduceMomentDegrees

/-! A second moment bound on the number of pairs outside the ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

theorem outside_square {r : ℕ} (hr : r ≤ n) :
    2*((n-r)*n^4) ≤ n^3*(n^2-r^2) + n*(n^2-r^2)^2 := by
  zify [hr,Nat.pow_le_pow_left hr 2]
  have hh : 0 ≤ (n:ℤ)*r*(2*n+r)*(n-r)^2 := by positivity
  linarith only [hh]

theorem Atlas.second (ha : Atlas n A a) :
    2 * (∑ x ∈ board n, (exposed n A x).card^2) ≤
      n^3 * deficit n A + 3*n*(deficit n A)^2 := by
  let W := n^2 - (region A).card^2
  let m := (graph A).card
  have hd : W+2*m ≤ deficit n A := ha.deficit_graph
  refine le_trans (b:=n^3*(W+2*m)+3*n*(W+2*m)^2) ?_
    (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)))
  have hi := ha.board_square le_rfl
  have ho := outside_square ha.size
  unfold W m
  linarith only [hi,ho]


end Holes


end
end Conjectures.Erdos272
