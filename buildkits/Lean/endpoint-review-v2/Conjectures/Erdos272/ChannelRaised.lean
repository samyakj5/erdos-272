module

public import Conjectures.Erdos272.ChannelMatrix
public import Conjectures.Erdos272.DescentHitPair

/-! Elevated charges use the same exterior marks. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}

variable {D : Block}
theorem le_raised (D : Block) (t : ℕ) (S : Block) : clipped t S ≤ Hit.raised D t S := by
  unfold Hit.raised
  split
  · exact le_rfl
  exact min_le_left ..

structure RowRaised (D : Block) (x y : ℤ) (t : ℕ) (S : Block) (w : Slot → Block) : Prop where
  step : ∀ i, ∀ z ∈ w i, Mark S x y z i
  cap : ∀ i, (w i).card ≤ t
  distinct : ∀ i j z, z ∈ w i → z ∈ w j → i=j
  pay : Hit.raised D t S ≤ (privateSet S x y).card +
    (∑ i ∈ slots (y-x).natAbs, (w i).card) + (if ∃ r, Hole S x y r then t else 0)

theorem RowRaised.row {w : Slot → Block} (h : RowRaised D x y t S w) : Row x y t S w :=
  ⟨h.step,h.cap,h.distinct,(le_raised ..).trans h.pay⟩

theorem buildRaised (hxy : x < y) (hs : S ∈ G) (hx : x ∈ S) (hy : y ∈ S) (hD : x ∈ D ∨ y ∈ D) (t : ℕ) :
    ∃ w, RowRaised D x y t S w := by
  by_cases hh : ∃ r, Hole S x y r
  · refine ⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩
    rw [ite_eq_left hh]
    apply le_trans _ (Nat.le_add_left ..)
    unfold Hit.raised
    split
    · exact min_le_left ..
    exact le_rfl
  obtain ⟨d,hd⟩ := leastJoin.exists_of_mem hx hy
  have hp : ∀ e, joins S x y e → d ∣ e :=
    fun e he => by_contra fun h => hh (hole_exists hxy hd he h)
  let P := reach S x y \ reachable S x d
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq (show min t P.card ≤ P.card from min_le_right ..)
  have assign (z) (hz : z ∈ W) : ∃ i ∈ slots (y-x).natAbs, Mark S x y z i := by
    obtain ⟨hz',hn⟩ := mem_sdiff.mp (hw hz)
    obtain ⟨hzS,hsp⟩ := mem_filter.mp hz'
    obtain ⟨r,p,b,ha,ht,hb,hm⟩ := precise hd.1 hp
      (fun hu => hn (mem_filter.mpr ⟨hzS,hu⟩)) hsp
    obtain ⟨u,hu,hp,hr⟩ := ha.order hs hxy
    refine ⟨(u,p),mem_slots.mpr ⟨(mem_filter.mp hu).1,hp⟩,?_⟩
    subst r
    exact ⟨ht,⟨b,ha,hb⟩,hm⟩
  choose! tag htag hmark using assign
  let w := fun i => W.filter fun z => tag z=i
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact hmark z hz'
  · exact fun _ => (card_filter_le ..).trans (he.le.trans (min_le_left ..))
  · exact fun _ _ _ hi hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hf : W.card ≤ ∑ i ∈ slots (y-x).natAbs, (w i).card := by
    apply count_cover
    exact fun z hz => ⟨tag z,htag z hz,mem_filter.mpr ⟨hz,rfl⟩⟩
  have ht : (S \ reachable S x d).card ≤ (privateSet S x y).card + P.card := by
    apply count_union
    intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    by_cases hr : z ∈ reach S x y
    · exact .inr (mem_sdiff.mpr ⟨hr,hu⟩)
    exact .inl (mem_sdiff.mpr ⟨hz,hr⟩)
  have hi := reachable_max (core_longest ⟨_,hx⟩) (join_pos hd.1) hx
  have hc := core_card S
  unfold Hit.raised
  split
  case isFalse h =>
    have : t ≤ (S \ reachable S x d).card := by
      by_contra! he
      exact h (.inl (Hit.hit_ray (by omega) hd.1 hD he))
    omega
  rw [card_sdiff_of_subset (show reachable S x d ⊆ S from filter_subset ..)] at ht
  unfold clipped
  omega

variable {w : Block → Slot → Block}
open DescentArm (missing)
theorem duesRaised (hf : Good G) (hxy : x < y) (hw : ∀ S ∈ G, RowRaised D x y t S (w S)) :
    Hit.totalHit D G t ≤ (∑ S ∈ G, (privateSet S x y).card) +
      (∑ i ∈ slots (y-x).natAbs, (collect G w i).card) +
        (∑ u ∈ (y-x).natAbs.divisors, t * absent G x y u) := by
  have h₁ := sum_le_sum (s:=G) (fun S hs => (hw S hs).pay)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=G) (t:=slots (y-x).natAbs)] at h₁
  apply h₁.trans
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    exact le_of_eq (sum_congr rfl fun i hi => (collect_card hf hxy (fun S hs => (hw S hs).row) hi).symm)
  apply (DescentArm.missing_count hf hxy t).trans
  simp only [absent,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show
      missing G x y ⊆ (y-x).natAbs.divisors from filter_subset ..),sum_const,smul_eq_mul]


end PairRay.Channel

end
end Conjectures.Erdos272
