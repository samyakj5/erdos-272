module

public import Conjectures.Erdos272.MillDominantClip
public import Conjectures.Erdos272.ReducePairs

/-! Use only the points still available in a branch of the two successive witness covers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace PairRay.Descent
open SharpClip

variable {n t : ℕ} {x y : ℤ} {G : Family} {W : Block}

theorem private_domain (hf : Good G) (hb : ∀ S ∈ G, S ⊆ W) (hx : Star G x) (hy : Star G y) :
    (∑ S ∈ G, (privateSet S x y).card) + (occupied G x y).card ≤ W.card := by
  have hp : occupied G x y ⊆ W := by
    intro z hz
    obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
    exact hb S hs (mem_filter.mp hz).1
  rw [← card_sdiff_add_card_eq_card hp]
  apply Nat.add_le_add_right
  apply count_disjoint (fun S => privateSet S x y)
  · intro S hs z hz
    refine mem_sdiff.mpr ⟨hb S hs (mem_sdiff.mp hz).1,?_⟩
    intro hw
    obtain ⟨T,ht,hw⟩ := mem_biUnion.mp hw
    have he := private_unique hf hx hy hs ht hz (mem_filter.mp hw).1
    subst T
    exact (mem_sdiff.mp hz).2 hw
  exact fun _ hs _ ht _ hz hw => private_unique hf hx hy hs ht hz (mem_sdiff.mp hw).1

theorem clipped_domain_lt (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W) (hx : Star G x) (hy : Star G y)
    (hxy : x < y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ W.card + SharpClip.clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  let g := (y-x).natAbs
  let P := fun u : ℕ => primeCost t (n-g) (g/u) u
  have hu (u : ℕ) (_ : u ∈ orders G x y) : P u ≤ (P u-u.totient)+u.totient := by omega
  have hsx := sum_le_sum hu
  rw [sum_add_distrib] at hsx
  have hv : orders G x y ⊆ g.divisors := filter_subset ..
  have hd := sum_le_sum (s:=orders G x y) (fun u _ =>
    show P u-u.totient ≤ charge t (n-g) g u from le_max_right ..)
  have he := sum_le_sum (s:=g.divisors \ orders G x y) (fun u _ =>
    show missingFee t u.primeFactors.card ≤ charge t (n-g) g u from le_max_left ..)
  have hj := sum_sdiff hv (f:=charge t (n-g) g)
  have hw := sum_le_sum (s:=G) (fun S hS => clipped_row (t:=t) hxy hS (hb hS) (hx hS) (hy hS))
  rw [sum_add_distrib,sum_add_distrib] at hw
  have hq := SharpClip.pure_total hf hxy hx' hy' t
  have hr := SharpClip.nonpure_total hf hxy t
  have hp := private_domain hf hs hx hy
  have hi := occupied_orders G hxy
  unfold SharpClip.clippedFee
  unfold P primeCost g at hsx hd
  unfold g at he hj
  omega

theorem clipped_domain (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W) (hx : Star G x) (hy : Star G y)
    (hne : x ≠ y) (hx' : x ∈ board n) (hy' : y ∈ board n) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤ W.card + SharpClip.clippedFee t (n-(y-x).natAbs) (y-x).natAbs := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact clipped_domain_lt hf hb hs hx hy h hx' hy' t
  rw [show (y-x).natAbs = (x-y).natAbs by omega]
  exact clipped_domain_lt hf hb hs hy hx h hy' hx' t

def fee (n t : ℕ) (x y : ℤ) :=
  SharpClip.clippedFee t (n-(y-x).natAbs) (y-x).natAbs

theorem pair (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    ShortBound.massSum G t ≤ W.card + fee n t x y := by
  by_cases hg : G.Nonempty
  · obtain ⟨S,hS⟩ := hg
    exact clipped_domain hf hb hs hx hy hne (hb hS (hx hS)) (hb hS (hy hS)) t
  simp [ShortBound.massSum,not_nonempty_iff_eq_empty.mp hg]

end PairRay.Descent
end
end Conjectures.Erdos272
