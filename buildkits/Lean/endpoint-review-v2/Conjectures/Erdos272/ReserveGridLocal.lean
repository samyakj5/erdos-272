module

public import Conjectures.Erdos272.ReserveGridSlot

/-! Assignment and payment of one aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n b t cost fee : ℕ} {F : Family} {c : ℤ}

def Limited (F : Family) (c : ℤ) (t : ℕ) : Prop :=
  ∀ S ∈ avoids (regular F) c, step S ≤ t

theorem visitor_limited (h : Limited F c t) (he : (visitors F c d).Nonempty) :
    d ≤ t := by
  obtain ⟨S,hs⟩ := he
  obtain ⟨hs,hc⟩ := mem_avoids.mp hs
  obtain ⟨hr,he⟩ := mem_byStep.mp hs
  rw [← he]
  exact h _ (mem_avoids.mpr ⟨hr,hc⟩)

theorem root_bounds (hb : Inside n F) (hc : c ∈ board n) (d : ℕ) :
    ∃ l r : ℕ,
      (Grid (cells (roots F c d) c d) l r ∨
       (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0)) ∧ (l+r)*d < n := by
  by_cases he : (roots F c d).Nonempty
  · have h := roots_slice F c d
    obtain ⟨l,r,hg⟩ := h.grid he
    have s : roots F c d ⊆ F := (roots_sub _ _ _).trans (step_sub Subset.rfl d)
    exact ⟨l,r,Or.inl hg,(h.bounds (hb.sub s) hg).2.2⟩
  · have := mem_board.mp hc
    exact ⟨0,0,Or.inr ⟨by simp [cells,not_nonempty_iff_eq_empty.mp he],rfl,rfl⟩,by simp; omega⟩

theorem aligned_slot (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d) (hr : Right F c) (ht : Limited F c t)
    (hp : RootedEstimate n d cost) (hm : d ≤ t → MixedEstimate n d fee) :
    ∃ (K : Pool) (A : Family), Slot n F c d K A ∧
      21*(byStep (regular F) d).card + 20*A.card ≤
        20*K.card + cost + (if d ≤ t then fee else 0) := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds hb hc d
  have cr := (roots_slice F c d).count
  have cv := ha.card_visitors
  have ct := visitors_roots F c d
  by_cases hv : (visitors F c d).Nonempty
  · obtain ⟨α,p,q,β,h⟩ := ha.window hf hr hv
    refine ⟨_,_,mixed_slot hf hb hc hd ha h l r,?_⟩
    have hdt := visitor_limited ht hv
    rw [card_image_of_injective _ (pair_inj c hd),ite_eq_left hdt,joint]
    have hrate := hm hdt _ _ _ _ _ _ l r hg hw h (ha.width hb hc h) (ha.reach hf h)
    have htrap := trapped_le hf hd h c
    omega
  · refine ⟨_,_,pure_slot hf hb c hd l r,?_⟩
    have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
    rw [card_image_of_injective _ (pair_inj c hd),card_empty]
    rcases hg with hg | ⟨hg,-⟩
    · have hrate := hp _ l r hg hw
      omega
    · rw [hg,card_empty] at cr
      omega

end ReserveGrid

end
end Conjectures.Erdos272
