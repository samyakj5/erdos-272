module

public import Conjectures.Erdos272.ReduceClippedTotal

/-! A divisor formula for the excess in a clipped pair count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

def stepFee (t L w f d : ℕ) := missingFee t w + (w*rayLimit t L d - f)

def clippedFee (t L g : ℕ) :=
  ∑ u ∈ g.divisors, stepFee t L u.primeFactors.card u.totient (g/u)

theorem clipped_fee_lt (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y)
    (hxy : x < y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ n + clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  let g := (y-x).natAbs
  let P := fun u : ℕ => u.primeFactors.card * rayLimit t (n-g) (g/u)
  have hu (u : ℕ) (_ : u ∈ orders G x y) : P u ≤ (P u-u.totient)+u.totient := by omega
  have hs := sum_le_sum hu
  rw [sum_add_distrib] at hs
  have hv : orders G x y ⊆ g.divisors := filter_subset ..
  have hd := sum_le_sum_of_subset (f:=fun u => P u-u.totient) hv
  have hw := sum_le_sum (s:=G) (fun S hS => clipped_row (t:=t) hxy hS (hb hS) (hx hS) (hy hS))
  rw [sum_add_distrib,sum_add_distrib] at hw
  have hq := pure_total hf hxy hx' hy' t
  have hr := nonpure_total hf hxy t
  have hp := private_sum hf hb hx hy
  have hi := occupied_orders G hxy
  unfold clippedFee stepFee
  rw [sum_add_distrib]
  unfold P g at hs hd
  omega

theorem clipped_fee (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y)
    (hne : x ≠ y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ n + clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact clipped_fee_lt hf hb hx hy h hx' hy' t
  rw [show (y-x).natAbs = (x-y).natAbs by omega]
  exact clipped_fee_lt hf hb hy hx h hy' hx' t


end PairRay


end
end Conjectures.Erdos272
