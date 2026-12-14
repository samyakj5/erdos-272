module

public import Conjectures.Erdos272.ReserveGridExCount

/-! Global allocation of the pairs not spent on blockers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {I : Finset ℕ} {K : ℕ → Pool} {A : ℕ → Family}
  {F : Family} {n t : ℕ} {c : ℤ}

open scoped Classical

structure Slots (n : ℕ) (F : Family) (c : ℤ) (I : Finset ℕ)
    (K : ℕ → Pool) (A : ℕ → Family) : Prop where
  slot : ∀ d ∈ I, Slot n F c d (K d) (A d)
  clear : ∀ d ∈ I, ∀ e ∈ K d, ¬ Blocked (blocks F c) d

def unused (n : ℕ) (F : Family) (c : ℤ) (I : Finset ℕ) (K : ℕ → Pool) : Pool :=
  links c (board n) \ (blockPool n c (blocks F c) ∪ I.biUnion K)

theorem Slots.remaining (h : Slots n F c I K A) (hf : Good F) (hb : Inside n F) :
    ((source F c) \ (bad F c ∪ I.biUnion A)).card ≤ (unused n F c I K).card := by
  apply count_crooked hf
  · exact fun _ hs => (mem_source.mp (mem_sdiff.mp hs).1).1
  · exact fun _ hs => (mem_source.mp (mem_sdiff.mp hs).1).2.1
  intro S hs
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
  have ha : ¬PureBlocked (blocks F c) c S := fun b =>
    hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,b⟩)))
  unfold PureBlocked at ha
  push Not at ha
  obtain ⟨e,he,hg⟩ := ha
  by_contra hnone
  have enter : ∀ f, Free S c f → ¬Blocked (blocks F c) (spanStep c f) →
      f ∈ I.biUnion K := by
    intro f hfree hn'
    by_contra hne
    have hb' := links_mono c (hb (mem_source.mp hs).1) hfree.1
    have np : f ∉ blockPool n c (blocks F c) := fun hf => hn' (mem_filter.mp hf).2
    exact hnone ⟨f,mem_sdiff.mpr ⟨hb',fun hu =>
      (mem_union.mp hu).elim np hne⟩,hfree⟩
  obtain ⟨d,hd,he'⟩ := mem_biUnion.mp (enter e he hg)
  have hne := h.clear d hd e he'
  apply hn
  refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨d,hd,
    (h.slot d hd).captures S hs ⟨e,he',he⟩ ?_⟩))
  intro f hfree heq
  obtain ⟨a,ha,hfa⟩ := mem_biUnion.mp (enter f hfree (by rwa [heq]))
  rwa [← heq,(h.slot a ha).label f hfa]

theorem Slots.total (h : Slots n F c I K A) (hf : Good F) (hb : Inside n F)
    (hc : c ∈ board n) :
    (source F c).card + (blockPool n c (blocks F c)).card + (∑ d ∈ I, (K d).card)
      ≤ (n-1).choose 2 + quota n c (blocks F c) + ∑ d ∈ I, (A d).card := by
  have hk : ∑ d ∈ I, (K d).card ≤ (I.biUnion K).card := by
    apply count_disjoint
    · exact fun d hd _ he => mem_biUnion.mpr ⟨d,hd,he⟩
    exact fun d hd a ha e h1 h2 =>
      ((h.slot d hd).label e h1).symm.trans ((h.slot a ha).label e h2)
  have sub : blockPool n c (blocks F c) ∪ I.biUnion K ⊆ links c (board n) :=
    union_subset (filter_subset ..) (biUnion_subset.mpr fun d hd => (h.slot d hd).board)
  have dis : Disjoint (blockPool n c (blocks F c)) (I.biUnion K) := by
    apply disjoint_left.mpr
    intro e hb' he
    obtain ⟨d,hd,he⟩ := mem_biUnion.mp he
    have := (mem_filter.mp hb').2
    rw [(h.slot d hd).label e he] at this
    exact h.clear d hd e he this
  have bp := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis, links_card hc, card_board] at bp
  have rs := h.remaining hf hb
  unfold unused at rs
  have rc := card_le_card_sdiff_add_card (s := source F c) (t := bad F c ∪ I.biUnion A)
  have ba := card_union_le (bad F c) (I.biUnion A)
  have be := bad_count hf hb c
  have aa := card_biUnion_le (s := I) (t := A)
  omega

end ReserveGrid

end
end Conjectures.Erdos272
