module

public import Conjectures.Erdos272.PairRayFixed
public import Conjectures.Erdos272.PairBudget

/-! Points charged privately and the occupied interior orders of a fixed pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n : ℕ} {S T B : Block} {F G : Family} {b : Bool}

def privateSet (S : Block) (x y : ℤ) := S \ reach S x y

def occupied (G : Family) (x y : ℤ) := G.biUnion fun S => reach S x y

theorem private_unique (hf : Good G) (hx : Star G x) (hy : Star G y)
    (hs : S ∈ G) (ht : T ∈ G) (hz : z ∈ privateSet S x y) (hz' : z ∈ T) : S = T := by
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  exact hf.unique hs ht (hx hs) (hy hs) hz (hx ht) (hy ht) hz'
    (fun h => hn (mem_filter.mpr ⟨hz,h⟩))

theorem occupied_orders (G : Family) (hxy : x < y) :
    ∑ u ∈ orders G x y, u.totient ≤ (occupied G x y).card := by
  · let H := G.image (fun S => reach S x y)
    have hb : OffBoard H (occupied G x y) x y := by
      intro S hs z hz _ _
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
      exact mem_biUnion.mpr ⟨T,ht,hz⟩
    have hs : orders G x y ⊆ orders H x y := by
      intro u hu
      obtain ⟨h1,h2,S,hs,hj⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h1,h2,_,mem_image_of_mem _ hs,join_reach hj hj⟩
    refine (sum_le_sum_of_subset hs).trans ?_
    have hi : ∑ u ∈ orders H x y, u.totient ≤ (interior (occupied G x y) x y).card :=
      interior_count hxy hb
    exact hi.trans (card_filter_le ..)

theorem private_sum (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y) :
    (∑ S ∈ G, (privateSet S x y).card) + (occupied G x y).card ≤ n := by
  have hp : occupied G x y ⊆ board n := by
    intro z hz
    obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
    exact hb hs (mem_filter.mp hz).1
  rw [← card_board n,← card_sdiff_add_card_eq_card hp]
  apply Nat.add_le_add_right
  apply count_disjoint (fun S => privateSet S x y)
  · intro S hs z hz
    refine mem_sdiff.mpr ⟨hb hs (mem_sdiff.mp hz).1,?_⟩
    intro hw
    obtain ⟨T,ht,hw⟩ := mem_biUnion.mp hw
    have he := private_unique hf hx hy hs ht hz (mem_filter.mp hw).1
    subst T
    exact (mem_sdiff.mp hz).2 hw
  exact fun _ hs _ ht _ hz hw => private_unique hf hx hy hs ht hz (mem_sdiff.mp hw).1


end PairRay


end
end Conjectures.Erdos272
