module

public import Conjectures.Erdos272.MillRegularShort
public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceApply

/-! The exact pair charge at each fringe threshold and a kernel-checked harmonic bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint

open ShortBound ShortBound.Reach PairRay.RayErrors
open ShortBound.Mid (Policy)

theorem reach_pair {b : Policy} (hl : 150 ≤ b.N) (hn : b.N ≤ n) (hu : n ≤ 1759) (t : ℕ) :
    PairCharge n t (Reach.fee b t) := by
  have hcost (m : ℕ) : m*unit ≤ up (m*unit) b.N*n :=
    (up_ge (by omega)).trans (Nat.mul_le_mul_left _ hn)
  unfold Reach.fee
  split
  next ht =>
    intro G x y hf hb hx hy hne
    have hm := PairRay.SharpClip.total1999 (n:=n) (by omega) ht hf hb hx hy hne
    nlinarith only [Nat.mul_le_mul_right unit hm,
      Nat.mul_le_mul_left t (hcost (PairRay.SharpClip.rate t))]
  exact weak_pair (by omega) (hcost 345)

def reachToll (b : Policy) : Prop :=
  PairRay.Descent.toll b.M b.M ≤ b.pt*b.N

end WorstPoint
end
end Conjectures.Erdos272
