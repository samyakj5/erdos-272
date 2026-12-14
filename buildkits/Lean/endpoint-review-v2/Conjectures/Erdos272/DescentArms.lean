module

public import Conjectures.Erdos272.DescentMarks

/-! Each exterior extension either pays directly or uses a primitive position. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

def ticket (G : Family) (S : Block) (x y : ℤ) (n t u p : ℕ) (b : Bool) :=
  let r := (y-x).natAbs/u*p
  if Outer S x y r p b then min (min t (spanRoom n x y b/r))
    (debt t ((y-x).natAbs/r) + (paid (occupied G x y) x y r b).card) else 0

def outerCost (G : Family) (S : Block) (x y : ℤ) (n t : ℕ) :=
  ∑ u ∈ orders G x y, ∑ p ∈ u.primeFactors, ∑ b : Bool, ticket G S x y n t u p b

theorem outer_payment (hxy : x < y) (hs : S ∈ G) (hb : S ⊆ board n)
    (hj : joins S x y d) (hp : ∀ e, joins S x y e → d ∣ e) :
    min t (reach S x y \ reachable S x d).card ≤ outerCost G S x y n t := by
  let D := ((orders G x y).sigma Nat.primeFactors) ×ˢ (univ : Finset Bool)
  let arm' := fun (i : (Σ _ : ℕ, ℕ) × Bool) =>
    let r := (y-x).natAbs/i.1.1*i.1.2
    if Outer S x y r i.1.2 i.2 then
      (arm n x y r i.2).filter fun z => Touch S x y z r
    else ∅
  let P := reach S x y \ reachable S x d
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq (show min t P.card ≤ P.card from min_le_right ..)
  have hsub : W.card ≤ ∑ i ∈ D, (W ∩ arm' i).card := by
    apply count_cover
    intro z hz
    obtain ⟨hz',hn⟩ := mem_sdiff.mp (hw hz)
    obtain ⟨hzS,hsp⟩ := mem_filter.mp hz'
    obtain ⟨r,p,b,ha,ht,hb'⟩ := extension_point hj hp
      (fun hu => hn (mem_filter.mpr ⟨hzS,hu⟩)) hsp
    obtain ⟨u,hu,hp,he⟩ := ha.order hs hxy
    refine ⟨(⟨u,p⟩,b),mem_product.mpr ⟨mem_sigma.mpr ⟨hu,hp⟩,mem_univ _⟩,
      mem_inter.mpr ⟨hz,?_⟩⟩
    simp only [arm',he,ite_eq_left ha]
    exact mem_filter.mpr ⟨ht.arm_mem (hb hzS) hb',ht⟩
  have hcap : W.card ≤ t := he.le.trans (min_le_left ..)
  change min t P.card ≤ _
  rw [← he]
  apply hsub.trans
  unfold D outerCost
  rw [sum_product,sum_sigma]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro b _
  simp only [arm',ticket]
  split
  next h =>
    have hv : (W ∩ ((arm n x y ((y-x).natAbs/u*p) b).filter
        (fun z => Touch S x y z ((y-x).natAbs/u*p)))).card ≤ t :=
      (card_le_card inter_subset_left).trans hcap
    refine le_min (le_min hv ((card_le_card (inter_subset_right.trans
      (filter_subset ..))).trans (arm_card ..))) ?_
    exact charge_arm hs hxy (Nat.pos_of_dvd_of_pos h.dv (by omega)) h.dv hv
      (fun _ hz => mem_filter.mp (mem_inter.mp hz).2)
  simp

theorem clipped_row (hxy : x < y) (hs : S ∈ G) (hb : S ⊆ board n) (hx : x ∈ S) (hy : y ∈ S) :
    clipped t S ≤ (privateSet S x y).card + outerCost G S x y n t +
      (if ∃ r, Hole S x y r then t else 0) := by
  split
  · exact le_trans (min_le_left ..) (Nat.le_add_left ..)
  next hn =>
    obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
    have hp : ∀ e, joins S x y e → d ∣ e :=
      fun e he => by_contra fun h => hn (hole_exists hxy hd he h)
    have hw := outer_payment (t:=t) hxy hs hb hd.1 hp
    have ht : (S \ reachable S x d).card ≤ (privateSet S x y).card +
        (reach S x y \ reachable S x d).card := by
      apply count_union
      intro z hz
      obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
      by_cases hr : z ∈ reach S x y
      · exact .inr (mem_sdiff.mpr ⟨hr,hu⟩)
      exact .inl (mem_sdiff.mpr ⟨hz,hr⟩)
    have hi := reachable_max (core_longest ⟨_,hx⟩) (join_pos hd.1) hx
    have hc := core_card S
    rw [card_sdiff_of_subset (show reachable S x d ⊆ S from filter_subset ..)] at ht
    unfold clipped
    omega

end PairRay.DescentArm
end
end Conjectures.Erdos272
