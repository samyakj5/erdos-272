module

public import Conjectures.Erdos272.ReduceSecond

/-! The second shortest-avoider threshold and the two-pair case in the middle range.
In a nonstar family with the two witnesses, the threshold is at least three
exactly when the family has at most one pair. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TwoPairs
open Finset
open scoped Classical

variable {n : ℕ} {c u : ℤ} {F : Family} {B Y S : Block}

/-- A singleton would force all rows to contain its unique point. -/
theorem row_two_le (h : WorstPoint.Witness F n c B) (hS : S ∈ F) : 2 ≤ S.card := by
  by_contra! hv
  have hp := card_pos.mpr (h.good.ne h.many hS)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨T,ht,ht',_⟩ := h.others x
  obtain ⟨z,hz,hz'⟩ := h.good.hits hS ht (h.good.ne h.many hS)
  rw [hx,mem_singleton] at hz
  exact ht' (hz ▸ hz')

/-- If the second avoider is a pair, one of its points differs from the
worst point. A short avoider of that point gives a distinct pair. -/
theorem second_pair_partner (h : WorstPoint.Witness F n c B)
    (r : WorstPoint.Second F c u Y) (hY : Y.card = 2) :
    Y ∈ F ∧ ∃ T ∈ F, T.card = 2 ∧ T ≠ Y := by
  have hex : ∃ x ∈ Y, x ≠ c := by
    by_contra! hbad
    have hsub : Y ⊆ ({c} : Block) := fun a ha => mem_singleton.mpr (hbad a ha)
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    omega
  obtain ⟨x,hx,hd⟩ := hex
  obtain ⟨T,ht,hn,hl⟩ := r.rest x hd
  have ht2 := row_two_le h ht
  refine ⟨(mem_avoids.mp r.misses).1,T,ht,by omega,?_⟩
  intro heq
  rw [heq] at hn
  exact hn hx

/-- The forward reduction can use the pair-count bound directly. -/
theorem three_le_second (h : WorstPoint.Witness F n c B) (r : WorstPoint.Second F c u Y)
    (huniq : (tiny F).card ≤ 1) : 3 ≤ Y.card := by
  have hl := row_two_le h (mem_avoids.mp r.misses).1
  by_contra! hv
  have he : Y.card = 2 := by omega
  obtain ⟨hy,T,ht,ht2,hne⟩ := second_pair_partner h r he
  exact hne (card_le_one.mp huniq T (mem_tiny.mpr ⟨ht,ht2.le⟩)
    Y (mem_tiny.mpr ⟨hy,he.le⟩))

/-- Conversely, when the second threshold is at least three, every pair
contains both distinguished points. The ordering of the two thresholds
already follows by taking a short avoider of the second point. -/
theorem three_le_second_iff (h : WorstPoint.Witness F n c B)
    (r : WorstPoint.Second F c u Y) : 3 ≤ Y.card ↔ (tiny F).card ≤ 1 := by
  refine ⟨?_,three_le_second h r⟩
  intro hl
  obtain ⟨T,ht,hu,hl'⟩ := h.others u
  have hk : Y.card ≤ B.card := (r.lower T (mem_avoids.mpr ⟨ht,hu⟩)).trans hl'
  have hsub : tiny F ⊆ ({({c,u} : Block)} : Family) := by
    intro S hg
    obtain ⟨hs,hc⟩ := mem_tiny.mp hg
    have hc' : c ∈ S := by
      by_contra hin
      have := h.lower S (mem_avoids.mpr ⟨hs,hin⟩)
      omega
    have hu' : u ∈ S := by
      by_contra hin
      have := r.lower S (mem_avoids.mpr ⟨hs,hin⟩)
      omega
    have he : ({c,u} : Block) ⊆ S := insert_subset hc' (singleton_subset_iff.mpr hu')
    exact mem_singleton.mpr (eq_of_subset_of_card_le he (by simpa [r.diff] using hc)).symm
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- A version of the witness selection lemma for the remaining one-pair branch. -/
theorem choose_second_three (h : WorstPoint.Witness F n c B) (hn : 2 ≤ n)
    (huniq : (tiny F).card ≤ 1) :
    ∃ u Y, WorstPoint.Second F c u Y ∧ 3 ≤ Y.card ∧ Y.card ≤ B.card := by
  obtain ⟨u,Y,r,_,hle⟩ := h.choose_second hn
  exact ⟨u,Y,r,three_le_second h r huniq,hle⟩

end Conjectures.Erdos272.Middle.TwoPairs
