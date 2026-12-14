module

public import Conjectures.Erdos272.ReduceSecond

/-! Short regular rows containing two specified points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

theorem index_pair (h : AP S) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hk : S.card = k) :
    ∃ p ∈ pairs (Ico (0:ℤ) k), pix (lo S) (step S) p.1 = x ∧
      pix (lo S) (step S) p.2 = y := by
  have hl := h.line
  have hs := lo_mem hl.ne
  have h0 : (cell (lo S) (step S) S).1 = 0 := by simp [cell,idx]
  have hw := hl.cell_width hs
  obtain ⟨i,hi,hi',hx'⟩ := hl.mem_cell hs hx
  obtain ⟨j,hj,hj',hy'⟩ := hl.mem_cell hs hy
  have hij : i < j := (pix_lt (c:=lo S) hl.pos).mp (by rwa [hx',hy'])
  exact ⟨(i,j),mem_pairs.mpr ⟨mem_Ico.mpr (by dsimp; omega),
    mem_Ico.mpr (by dsimp; omega),hij⟩,hx',hy'⟩

theorem pair_determines (h : AP S) (h' : AP T) (hk : S.card = T.card)
    {i j : ℤ} (hij : i < j)
    (hx : pix (lo S) (step S) i = pix (lo T) (step T) i)
    (hy : pix (lo S) (step S) j = pix (lo T) (step T) j) : S = T := by
  unfold pix at hx hy
  have hd : (step S:ℤ) = step T :=
    mul_right_cancel₀ (show j-i ≠ 0 by omega) (by linarith only [hx,hy])
  have he : step S = step T := by omega
  rw [he] at hx
  have hl : lo S = lo T := add_right_cancel hx
  have hw := h.line.width
  rw [he,hk,hl] at hw
  exact h.line.ext (he.symm ▸ h'.line) hl (by have := h'.line.width; omega)

theorem short_fixed (hxy : x < y) (hx : Star G x) (hy : Star G y)
    (ha : ∀ S ∈ G, AP S) (hk : ∀ S ∈ G, S.card = k) : G.card ≤ k.choose 2 := by
  have hc : (pairs (Ico (0:ℤ) k)).card = k.choose 2 := by simp [card_pairs]
  rw [← hc]
  apply count_cert (fun S p => pix (lo S) (step S) p.1 = x ∧ pix (lo S) (step S) p.2 = y)
  · exact fun S hs => index_pair (ha S hs) (hx hs) (hy hs) hxy (hk S hs)
  intro S hs T ht p hp h1 h2
  exact pair_determines (ha S hs) (ha T ht) ((hk S hs).trans (hk T ht).symm)
    (mem_pairs.mp hp).2.2 (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

theorem short_total (hxy : x < y) (hx : Star G x) (hy : Star G y)
    (ha : ∀ S ∈ G, AP S) (hk : ∀ S ∈ G, S.card < k) : G.card ≤ k.choose 3 := by
  induction k generalizing G with
  | zero =>
    have he : G = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨S,hs⟩ => (hk S hs).not_ge (Nat.zero_le _)
    simp [he]
  | succ k ih =>
    let U := G.filter fun S => S.card < k
    let V := G.filter fun S => S.card = k
    have hv : G.card ≤ V.card + U.card := by
      apply count_union
      intro S hs
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (hk _ hs)) with h|h
      · exact .inl (mem_filter.mpr ⟨hs,h⟩)
      exact .inr (mem_filter.mpr ⟨hs,h⟩)
    have hu' : U ⊆ G := filter_subset ..
    have hv' : V ⊆ G := filter_subset ..
    rw [Nat.choose_succ_succ]
    exact hv.trans (Nat.add_le_add
      (short_fixed hxy (hx.sub hv') (hy.sub hv') (fun S hs => ha S (hv' hs))
        (fun _ hs => (mem_filter.mp hs).2))
      (ih (hx.sub hu') (hy.sub hu') (fun S hs => ha S (hu' hs))
        (fun _ hs => (mem_filter.mp hs).2)))

def smallProgressions (F : Family) (k : ℕ) := (regular F).filter fun S => S.card < k

theorem Second.short_regular (w : Witness F n c B) (r : Second F c u Y)
    (hh : k ≤ Y.card) (hk : Y.card ≤ B.card) :
    (smallProgressions F k).card ≤ k.choose 3 := by
  let U := smallProgressions F k
  have sub : U ⊆ regular F := filter_subset ..
  have hF := sub.trans (regular_sub F)
  have hc : Star U c := by
    intro S hs
    by_contra h
    have hu := w.lower S (mem_avoids.mpr ⟨hF hs,h⟩)
    exact (mem_filter.mp hs).2.not_ge (hh.trans (hk.trans hu))
  have hu : Star U u := by
    intro S hs
    by_contra h
    have hv := r.lower S (mem_avoids.mpr ⟨hF hs,h⟩)
    exact (mem_filter.mp hs).2.not_ge (hh.trans hv)
  have ha : ∀ S ∈ U, AP S := fun _ hs => (mem_regular.mp (sub hs)).2.1
  have hl : ∀ S ∈ U, S.card < k := fun _ hs => (mem_filter.mp hs).2
  rcases lt_or_gt_of_ne r.diff with h|h
  · exact short_total h hc hu ha hl
  exact short_total h hu hc ha hl


end WorstPoint


end
end Conjectures.Erdos272
