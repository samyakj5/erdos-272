module

public import Conjectures.Erdos272.ReserveGridFrame

/-! Disjointness and coverage of the primitive pairs counted by volume. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n l r : ℕ} {V : Pool} {e : Pair}

def pools (α p q β : ℤ) (l r : ℕ) : Pool :=
  sift (pairs (foot α p l r)) ∪
    (sift (Ico α p ×ˢ far q β r) ∪ sift (touching (Ioc q β) (far q β r)))

theorem far_pair
    (he : e ∈ sift (Ico α p ×ˢ far q β r) ∪ sift (touching (Ioc q β) (far q β r))) :
    e.2 ∈ far q β r := by
  rcases mem_union.mp he with he|he
  · exact (mem_product.mp (mem_sift.mp he).1).2
  obtain ⟨hp,hx|hy⟩ := mem_touching.mp (mem_sift.mp he).1
  · obtain ⟨-,hy,hxy⟩ := mem_pairs.mp hp
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1.trans hxy,(mem_Ioc.mp hy).2⟩
  · exact hy

theorem Frame.pool_count (h : Frame V G α p q β l r) :
    supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) =
      (pools α p q β l r).card := by
  have d1 : Disjoint (sift (Ico α p ×ˢ far q β r)) (sift (touching (Ioc q β) (far q β r))) := by
    apply disjoint_left.mpr
    intro e he he'
    have h1 := mem_Ico.mp (mem_product.mp (mem_sift.mp he).1).1
    have h2 := mem_Ioc.mp (mem_pairs.mp (mem_touching.mp (mem_sift.mp he').1).1).1
    have := h.win.middle
    omega
  have d2 : Disjoint (sift (pairs (foot α p l r)))
      (sift (Ico α p ×ˢ far q β r) ∪ sift (touching (Ioc q β) (far q β r))) := by
    apply disjoint_left.mpr
    intro e he he'
    have h1 := (mem_pairs.mp (mem_sift.mp he).1).2.1
    have h2 := mem_Ioc.mp (far_pair he')
    have := h.win.middle
    unfold foot at h1
    split at h1
    · rw [mem_Ico] at h1
      omega
    rw [mem_marks] at h1
    omega
  rw [pools,card_union_of_disjoint d2,card_union_of_disjoint d1,supply,Nat.add_assoc]

theorem Window.reserved_left (h : Window G α p q β)
    (he : e ∈ sift (pairs (Ico α p))) : e ∈ reserved G α p q β := by
  obtain ⟨he,hg⟩ := mem_sift.mp he
  obtain ⟨hx,hy,hl⟩ := mem_pairs.mp he
  rw [mem_Ico] at hx hy
  refine h.mem_reserved.mpr ⟨hl,hg,Or.inl hx,Or.inl hy,?_⟩
  intro ht
  obtain ⟨s,hs,hs'⟩ := h.start
  have := ht s hs
  simp only [mem_Icc] at this
  omega

theorem Window.reserved_right (h : Window G α p q β)
    (he : e ∈ sift (touching (Ioc q β) (far q β r))) : e ∈ reserved G α p q β := by
  obtain ⟨he,hg⟩ := mem_sift.mp he
  obtain ⟨hx,hy,hl⟩ := mem_pairs.mp (mem_touching.mp he).1
  rw [mem_Ioc] at hx hy
  refine h.mem_reserved.mpr ⟨hl,hg,Or.inr hx,Or.inr hy,?_⟩
  intro ht
  obtain ⟨s,hs,hs'⟩ := h.finish
  have := ht s hs
  simp only [mem_Icc] at this
  omega

theorem Window.reserved_cross (h : Window G α p q β)
    (he : e ∈ sift (Ico α p ×ˢ far q β r)) :
    e ∈ reserved G α p q β ∨ e ∈ transversals G α p q β := by
  obtain ⟨he,hg⟩ := mem_sift.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp he
  rw [mem_Ico] at hx
  have h' := mem_Ioc.mp (far_sub _ _ _ hy)
  have := h.middle
  by_cases ht : Transversal G e.1 e.2
  · exact Or.inr (h.mem_transversals.mpr ⟨hg,⟨hx.1,hx.2,h'⟩,ht⟩)
  exact Or.inl (h.mem_reserved.mpr ⟨by omega,hg,Or.inl hx,Or.inr h',ht⟩)

theorem Frame.root_pair (h : Frame V G α p q β l r)
    (he : e ∈ sift (pairs (foot α p l r))) :
    e ∈ bills V l r ∪ reserved G α p q β ∨ e ∈ candidates p l r \ V := by
  unfold foot at he
  split at he
  · exact Or.inl (mem_union.mpr (Or.inr (h.win.reserved_left he)))
  next hr =>
    by_cases hb : e ∈ bills V l r
    · exact Or.inl (mem_union.mpr (Or.inl hb))
    have hg := h.grid hr
    obtain ⟨hx,hn,-⟩ := hg.absent (q := e) (mem_sdiff.mpr ⟨he,hb⟩)
    refine Or.inr (mem_sdiff.mpr ⟨?_,hn⟩)
    obtain ⟨hx,hy⟩ := mem_box.mp hx
    refine mem_rect.mpr ⟨hx,?_,hy.2⟩
    obtain ⟨f,hf,hf'⟩ := hg.left
    have := h.reaches f hf
    by_contra! h'
    exact hb (mem_filter.mpr ⟨he,f,hf,by omega⟩)

theorem Frame.payment (h : Frame V G α p q β l r) :
    supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) ≤
      (bills V l r ∪ reserved G α p q β).card +
      ((candidates p l r \ V).card + (transversals G α p q β).card) := by
  rw [h.pool_count]
  refine le_trans ?_ (Nat.add_le_add_left (card_union_le ..) _)
  apply count_union
  intro e he
  rcases mem_union.mp he with he|he
  · exact (h.root_pair he).imp id (fun h => mem_union.mpr (Or.inl h))
  rcases mem_union.mp he with he|he
  · exact (h.win.reserved_cross he).imp (fun h => mem_union.mpr (Or.inr h))
      (fun h => mem_union.mpr (Or.inr h))
  exact Or.inl (mem_union.mpr (Or.inr (h.win.reserved_right he)))

end ReserveGrid

end
end Conjectures.Erdos272
