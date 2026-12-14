module

public import Conjectures.Erdos272.ReduceSecond
public import Conjectures.Erdos272.Statement

/-! Reduction of the indexed maximum to the two successive avoider sizes. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.MiddleGoal
open Finset WorstPoint

variable {n : ℕ} {F : Family} {c : ℤ} {B : Block}

/-- The first avoider omits a board point, so the last possible height is n - 1. -/
theorem height_lt (w : Witness F n c B) : B.card < n := by
  obtain ⟨hB, hc⟩ := mem_avoids.mp w.misses
  have hsub : B ⊆ (board n).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hc (he ▸ hx), w.inside hB hx⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem w.point, card_board] at hcard
  have htwo := w.two
  omega

/-- The abstract second point can be required to lie on the board.
If a point outside the board was selected, its shortest avoider is globally
shortest. Every other board point distinct from c then admits that same size. -/
theorem second_on_board (w : Witness F n c B) (hn : 2 ≤ n) :
    ∃ u ∈ board n, ∃ Y, Second F c u Y ∧ 2 ≤ Y.card ∧ Y.card ≤ B.card := by
  obtain ⟨u, Y, r, htwo, hle⟩ := w.choose_second hn
  by_cases hu : u ∈ board n
  · exact ⟨u, hu, Y, r, htwo, hle⟩
  have he : ((board n).erase c).Nonempty := by
    rw [← card_pos, card_erase_of_mem w.point, card_board]
    omega
  obtain ⟨v, hv⟩ := he
  obtain ⟨hvc, hvb⟩ := mem_erase.mp hv
  obtain ⟨T, hT, htv, ht⟩ := r.rest v hvc
  have hmin (S : Block) (hs : S ∈ F) : Y.card ≤ S.card :=
    r.lower S (mem_avoids.mpr ⟨hs, fun h => hu (w.inside hs h)⟩)
  have heq : T.card = Y.card := le_antisymm ht (hmin T hT)
  refine ⟨v, hvb, T, ⟨hvc.symm, mem_avoids.mpr ⟨hT, htv⟩, ?_, ?_⟩,
    htwo.trans (hmin T hT), ht.trans hle⟩
  · intro S hs
    exact ht.trans (hmin S (mem_avoids.mp hs).1)
  · rw [heq]
    exact r.rest

/-- Only the nonstar case with actual sizes 2 ≤ k ≤ h < n needs an upper bound.
Here k is Y.card and h is D.card. Both distinguished points are on the board. -/
theorem bound_of_slices (hn : 21 ≤ n)
    (upper : ∀ {G : Family} {a v : ℤ} {D Y : Block},
      Witness G n a D → Second G a v Y → v ∈ board n →
      2 ≤ Y.card → Y.card ≤ D.card → D.card < n → G.card ≤ szabo n)
    (hf : Good F) (hb : Inside n F) : F.card ≤ szabo n := by
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x, hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  · obtain ⟨a, D, w⟩ := exists_witness hf hb (by omega) hm hs
    obtain ⟨v, hv, Y, r, htwo, hle⟩ := second_on_board w (by omega)
    exact upper w r hv htwo hle (height_lt w)
  unfold szabo base
  omega

/-- The indexed formulation on one board, with only the two-avoider upper
bound left to supply. The lower construction and the star bound are unconditional. -/
theorem indexed_of_slices (hn : 21 ≤ n)
    (upper : ∀ {G : Family} {a v : ℤ} {D Y : Block},
      Witness G n a D → Second G a v Y → v ∈ board n →
      2 ≤ Y.card → Y.card ≤ D.card → D.card < n → G.card ≤ szabo n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  refine ⟨indexed_iff.mpr (realizable_iff.mpr (szabo_lower (by omega))), ?_⟩
  intro t ht
  obtain ⟨G, hb, hf, rfl⟩ := realizable_iff.mp (indexed_iff.mp ht)
  exact (bound_of_slices hn upper hf hb).trans_eq (szabo_eq (by omega))

end Conjectures.Erdos272.Middle.MiddleGoal
