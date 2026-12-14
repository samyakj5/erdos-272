module

public import Conjectures.Erdos272.ShortCover

/-! Choose a point for which the shortest member missing it is as large as possible. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace WorstPoint
open ShortBound Holes
variable {c a : ℤ}

def gaps (F : Family) (c : ℤ) := crooked (avoids F c)
def ordinary (F : Family) := byStep (regular F) 1

structure Witness (F : Family) (n : ℕ) (c : ℤ) (B : Block) : Prop where
  good : Good F
  inside : Inside n F
  many : 2 ≤ F.card
  point : c ∈ board n
  misses : B ∈ avoids F c
  lower : ∀ S ∈ avoids F c, B.card ≤ S.card
  others : shortWitnesses F B.card
  two : 2 ≤ B.card

theorem exists_witness (hf : Good F) (hb : Inside n F) (hn : 0 < n) (hm : 2 ≤ F.card)
    (hs : ¬ ∃ x, Star F x) :
    ∃ c B, Witness F n c B := by
  have h (x : ℤ) : ∃ S ∈ avoids F x, ∀ T ∈ avoids F x, S.card ≤ T.card := by
    have he : (avoids F x).Nonempty := by
      by_contra hv
      exact hs ⟨x,fun S hS => by
        by_contra hx
        exact hv ⟨S,mem_avoids.mpr ⟨hS,hx⟩⟩⟩
    exact exists_min_image (avoids F x) card he
  choose V hV hV' using h
  obtain ⟨c,hc,hc'⟩ := exists_max_image (board n) (fun x => (V x).card)
    (card_pos.mp (by rwa [card_board]))
  refine ⟨c,V c,hf,hb,hm,hc,hV c,hV' c,?_,?_⟩
  · intro x
    by_cases hx : x ∈ board n
    · exact ⟨V x,(mem_avoids.mp (hV x)).1,(mem_avoids.mp (hV x)).2,hc' _ hx⟩
    have hh := (mem_avoids.mp (hV c)).1
    exact ⟨V c,hh,fun hv => hx (hb hh hv),le_rfl⟩
  · have hu := (mem_avoids.mp (hV c)).1
    have he := hf.ne hm hu
    by_contra! h₁
    have h₂ := card_pos.mpr he
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (V c).card=1 by omega)
    apply hs
    refine ⟨x,fun T ht => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hf.hits hu ht he
    rw [hx,mem_singleton] at hy
    rwa [← hy]

theorem Witness.agrees (h : Witness F n c B) (hn : 5000 ≤ n) :
    ∃ a, Limits n B.card (ordinary F) (gaps F c) a := by
  have hs : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have hg : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have hu : gaps F c ∪ ordinary F ⊆ F := union_subset hg hs
  obtain ⟨a,ha⟩ := atlas_of h.good h.inside hs
    (fun _ hS => byStep_line (F:=F) Subset.rfl hS)
  have hB := avoids_sub _ _ h.misses
  have hh (S : Block) (hS : S ∈ gaps F c) : ∃ x ∈ B, x ∈ S :=
    h.good.hits hB (hg hS) (h.good.ne h.many hB)
  refine ⟨a,⟨⟨ha,h.inside.sub hu,h.good.sub hu,fun _ hS => (mem_crooked.mp hS).2,
    fun _ hS => h.lower _ (mem_crooked.mp hS).1⟩,?_,B,h.inside hB,le_rfl,hh⟩⟩
  intro t
  exact (PairRay.budget5000 hn).clipped_cover h.good h.inside hg h.others hB le_rfl hh
    (fun _ hx _ hy _ => PairRay.on_board5000 hn hx hy)

theorem Witness.divide (_h : Witness F n c B) :
    F.card ≤ (tiny F).card + (regular F).card + (crooked (through F c)).card +
      (gaps F c).card := by
  have ht : (crooked F).card ≤ (crooked (through F c)).card + (gaps F c).card := by
    apply count_union
    intro S hs
    obtain ⟨hs,hn⟩ := mem_crooked.mp hs
    by_cases hh : c ∈ S
    · exact .inl (mem_crooked.mpr ⟨mem_through.mpr ⟨hs,hh⟩,hn⟩)
    exact .inr (mem_crooked.mpr ⟨mem_avoids.mpr ⟨hs,hh⟩,hn⟩)
  have := split_regular F
  omega

theorem Witness.tiny_small (h : Witness F n c B) : (tiny F).card ≤ 2*n := by
  by_cases he : (tiny F).Nonempty
  · obtain ⟨S,hs⟩ := he
    obtain ⟨hs,hs'⟩ := mem_tiny.mp hs
    apply le_trans _ (Nat.mul_le_mul_right _ hs')
    apply count_cover_le (fun c => tiny (through F c))
    · intro T ht
      obtain ⟨ht,ht'⟩ := mem_tiny.mp ht
      obtain ⟨x,hx,hy⟩ := h.good.hits hs ht (h.good.ne h.many hs)
      exact ⟨x,hx,mem_tiny.mpr ⟨mem_through.mpr ⟨ht,hy⟩,ht'⟩⟩
    intro c _
    exact (tiny_count h.good h.inside (through_sub F c) (star_through F c)).trans
      ((card_filter_le ..).trans_eq (card_board n))
  simp [not_nonempty_iff_eq_empty.mp he]

theorem Witness.tiny_large (h : Witness F n c B) (hl : 2 < B.card) :
    (tiny F).card ≤ B.card := by
  have hs : tiny F ⊆ tiny (through F c) := by
    intro S hS
    obtain ⟨hS,ht⟩ := mem_tiny.mp hS
    have hc : c ∈ S := by
      by_contra h'
      exact hl.not_ge ((h.lower _ (mem_avoids.mpr ⟨hS,h'⟩)).trans ht)
    exact mem_tiny.mpr ⟨mem_through.mpr ⟨hS,hc⟩,ht⟩
  have hu : available F c n ⊆ B := fun _ hx => (mem_available.mp hx).2 _ h.misses
  exact (card_le_card hs).trans ((tiny_count h.good h.inside (through_sub F c)
    (star_through F c)).trans (card_le_card hu))

end WorstPoint

end
end Conjectures.Erdos272
