module

public import Conjectures.Erdos272.ReduceDominant

/-! Use a second short avoider to count all but a fixed-pair family. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes

namespace WorstPoint
variable {a c u : ℤ} {Y : Block}

/-- A shortest avoider of a point with the second highest minimum. -/
structure Second (F : Family) (c u : ℤ) (Y : Block) : Prop where
  diff : c ≠ u
  misses : Y ∈ avoids F u
  lower : ∀ S ∈ avoids F u, Y.card ≤ S.card
  rest : ∀ x : ℤ, x ≠ c → ∃ T ∈ F, x ∉ T ∧ T.card ≤ Y.card

theorem Witness.choose_second (h : Witness F n c B) (hn : 2 ≤ n) :
    ∃ u Y, Second F c u Y ∧ 2 ≤ Y.card ∧ Y.card ≤ B.card := by
  have first (x : ℤ) : ∃ S ∈ avoids F x, ∀ T ∈ avoids F x, S.card ≤ T.card := by
    obtain ⟨T,hT,hx,_⟩ := h.others x
    exact exists_min_image (avoids F x) card ⟨T,mem_avoids.mpr ⟨hT,hx⟩⟩
  choose W hw hm using first
  have he : ((board n).erase c).Nonempty := by
    rw [← card_pos,card_erase_of_mem h.point,card_board]
    omega
  obtain ⟨u,hu,hg⟩ := exists_max_image _ (fun x => (W x).card) he
  have hY := (mem_avoids.mp (hw u)).1
  refine ⟨u,W u,⟨(mem_erase.mp hu).1.symm,hw u,hm u,?_⟩,?_,?_⟩
  · intro x hx
    by_cases hv : x ∈ board n
    · exact ⟨W x,(mem_avoids.mp (hw x)).1,(mem_avoids.mp (hw x)).2,
        hg x (mem_erase.mpr ⟨hx,hv⟩)⟩
    exact ⟨W u,hY,fun hh => hv (h.inside hY hh),le_rfl⟩
  · by_contra! hv
    have hp := card_pos.mpr (h.good.ne h.many hY)
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (W u).card = 1 by omega)
    obtain ⟨S,hs,hs',_⟩ := h.others x
    obtain ⟨z,hz,hz'⟩ := h.good.hits hY hs (h.good.ne h.many hY)
    rw [hx,mem_singleton] at hz
    exact hs' (hz ▸ hz')
  obtain ⟨S,hs,hn',hs'⟩ := h.others u
  exact (hm u S (mem_avoids.mpr ⟨hs,hn'⟩)).trans hs'

def mainRows (F : Family) (k : ℕ) := (crooked F).filter (fun S => k ≤ S.card)

theorem Witness.main_data (h : Witness F n c B) {k : ℕ} :
    ∃ a, Data n k (ordinary F) (mainRows F k) a := by
  have hs : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have hg : mainRows F k ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have hu : mainRows F k ∪ ordinary F ⊆ F := union_subset hg hs
  obtain ⟨a,ha⟩ := atlas_of h.good h.inside hs
    (fun _ hS => byStep_line (F:=F) Subset.rfl hS)
  exact ⟨a,⟨ha,h.inside.sub hu,h.good.sub hu,
    fun _ hs => (mem_crooked.mp (mem_filter.mp hs).1).2, fun _ hs => (mem_filter.mp hs).2⟩⟩

theorem Second.short (h : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card) :
    F.card ≤ (tiny F).card + (regular F).card + n + (mainRows F Y.card).card := by
  let L := (crooked F).filter (fun S => S.card < Y.card)
  have sub : L ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have hc : Star L c := by
    intro S hS
    by_contra hv
    exact (mem_filter.mp hS).2.not_ge (hk.trans (h.lower S (mem_avoids.mpr ⟨sub hS,hv⟩)))
  have hu : Star L u := by
    intro S hS
    by_contra hv
    exact (mem_filter.mp hS).2.not_ge (r.lower S (mem_avoids.mpr ⟨sub hS,hv⟩))
  have hnum : L.card ≤ n := by
    by_cases he : L.Nonempty
    · have hi := PairRay.fixed_pair (h.good.sub sub) (h.inside.sub sub) hc hu r.diff
        (fun _ hS => (mem_crooked.mp (mem_filter.mp hS).1).2) he
      omega
    simp [not_nonempty_iff_eq_empty.mp he]
  have ht : (crooked F).card ≤ L.card + (mainRows F Y.card).card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card Y.card with hl|hl
    · exact .inl (mem_filter.mpr ⟨hs,hl⟩)
    exact .inr (mem_filter.mpr ⟨hs,hl⟩)
  have := split_regular F
  omega

end WorstPoint

end
end Conjectures.Erdos272
