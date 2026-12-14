module

public import LeanNext.HeightCharge

/-!
The large-height claim in paper/tex/pairs.tex, Proposition pairs-pre.
The existing GatePay.rooted estimate already accounts for all interior
intervals. Only the intervals anchored at one of the two ends remain.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightBase
open Finset WorstPoint AvoidanceHeight
open scoped BigOperators Classical
noncomputable section

variable {n m : ℕ} {F G : Family} {S T A H K : Block} {c : ℤ}

/-- A counterexample with c in the left half and large avoiding minimum m. -/
structure High (F : Family) (n m : ℕ) (c : ℤ) : Prop where
  good : Good F
  inside : Inside n F
  point : c ∈ board n
  left : 2*c ≤ (n:ℤ)+1
  big : szabo n < F.card
  lower : ∀ S ∈ avoids F c, m ≤ S.card
  tall : n+3 ≤ 2*m

def fronts (F : Family) (c : ℤ) : Family :=
  (avoids F c).filter fun S => AP S ∧ lo S = c+1

def backs (F : Family) (n : ℕ) (c : ℤ) : Family :=
  (avoids F c).filter fun S => AP S ∧ hi S = n

theorem width (h : Line S 1) : hi S - lo S = (S.card : ℤ)-1 := by
  simpa using h.width

theorem High.shorter (w : High F n m c) : m < n := by
  have h := gap_many w.good w.inside w.point w.big
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have hsize := (w.lower T ht).trans (card_le_card (off w.inside ht))
  rw [card_erase_of_mem w.point,card_board] at hsize
  have := mem_board.mp w.point
  omega

theorem High.line (w : High F n m c) (hs : S ∈ avoids F c) (ha : AP S) :
    Line S 1 := by
  have h := (ha.line.bounds (w.inside (avoids_sub F c hs))).2.2
  have hp := ha.line.pos
  have he : step S = 1 := by
    by_contra hn
    have h1 := w.lower S hs
    have h2 := w.tall
    have h3 := Nat.mul_le_mul_left (S.card-1) (show 2 ≤ step S by omega)
    omega
  exact he ▸ ha.line

theorem High.right (w : High F n m c) (hs : S ∈ avoids F c) (hl : Line S 1) :
    c < lo S ∧ hi S ≤ n ∧ S.card ≤ (n:ℤ)-c := by
  have hb := hl.bounds (w.inside (avoids_sub F c hs))
  have hw := width hl
  have hm := w.lower S hs
  have ht := w.tall
  have hp := w.left
  have h : c < lo S := by
    by_contra! h
    exact (mem_avoids.mp hs).2 (hl.fills (lo_mem hl.ne) (hi_mem hl.ne) h
      (by omega) (by simp))
  omega

/-- Any non-boundary interval has an opening already reserved by
GatePay.rooted. There is no need to estimate its number by a rectangle. -/
theorem High.budget (w : High F n m c) :
    n < (gaps F c).card + (available F c n).card +
      (fronts F c).card + (backs F n c).card := by
  let V := (avoids F c).filter AP
  let I := V.filter fun S => c+1 < lo S ∧ hi S < n
  have paid : I.card ≤ (GatePay.openings F n c).card := by
    apply count_cert (fun S p => S = Ioo p.1 p.2)
    · intro S hs
      obtain ⟨hs,hlo,hhi⟩ := mem_filter.mp hs
      obtain ⟨hs,ha⟩ := mem_filter.mp hs
      have hl := w.line hs ha
      have hp := mem_board.mp w.point
      have hs' := lo_le (hi_mem hl.ne)
      have he : S = Ioo (lo S-1) (hi S+1) := by
        ext z
        rw [Finset.ext_iff.mp hl.interval z,mem_Icc,mem_Ioo]
        omega
      refine ⟨(lo S-1,hi S+1),mem_filter.mpr ⟨mem_links.mpr ?_,?_,?_⟩,he⟩
      · simp only [mem_board]
        omega
      · exact (show c < lo S-1 by omega)
      · exact he ▸ avoids_sub F c hs
    · exact fun _ _ _ _ _ _ h h' => h.trans h'.symm
  have split : V.card ≤ I.card + (fronts F c ∪ backs F n c).card := by
    apply count_union
    intro S hs
    obtain ⟨ht,ha⟩ := mem_filter.mp hs
    have hr := w.right ht (w.line ht ha)
    by_cases h1 : lo S = c+1
    · exact .inr (mem_union_left _ (mem_filter.mpr ⟨ht,ha,h1⟩))
    by_cases h2 : hi S = n
    · exact .inr (mem_union_right _ (mem_filter.mpr ⟨ht,ha,h2⟩))
    exact .inl (mem_filter.mpr ⟨hs,by omega,by omega⟩)
  have hu := card_union_le (fronts F c) (backs F n c)
  have hg : V.card + (gaps F c).card = (avoids F c).card :=
    card_filter_add_card_filter_not _
  have hm := (gap_many w.good w.inside w.point w.big).trans (card_le_card (avoids_sub F c))
  have hroot := GatePay.rooted w.good w.inside w.point (by omega)
  have hbase := base_decomp w.point
  have htotal := split_through F c
  have hbig := w.big
  unfold szabo at hbig
  omega

theorem High.baseline (w : High F n m c) :
    (gaps F c).card + (available F c n).card ≤ n-1 := by
  by_cases hs : 2 ≤ (available F c n).card
  · exact (ReducedPairs.leaf_reduction w.good w.inside w.point w.big hs).2
  have h := (le_min_iff.mp (pairs_large w.good w.inside w.point w.lower w.tall w.shorter)).1
  have he := edge_bound ((board n).erase c)
  rw [card_erase_of_mem w.point,card_board] at he
  have := w.shorter
  have := w.tall
  omega

/-- The number of intervals at a single end is at most the number of
possible lengths. -/
theorem High.lengths (w : High F n m c) (G : Family)
    (sub : G ⊆ (avoids F c).filter AP)
    (anchored : ∀ S ∈ G, ∀ T ∈ G, lo S = lo T ∨ hi S = hi T)
    (he : G.Nonempty) :
    ∃ H ∈ G, G.card ≤ H.card-m+1 := by
  obtain ⟨H,hH,hmax⟩ := exists_max_image G card he
  have hm := w.lower H (mem_filter.mp (sub hH)).1
  have aux : G.card ≤ (Icc m H.card).card := by
    apply count_inj card
    · exact fun S hs => mem_Icc.mpr ⟨w.lower S (mem_filter.mp (sub hs)).1,hmax S hs⟩
    · intro S hs T ht h
      obtain ⟨hs',ha⟩ := mem_filter.mp (sub hs)
      obtain ⟨ht',hb⟩ := mem_filter.mp (sub ht)
      have ls := w.line hs' ha
      have lt := w.line ht' hb
      have h1 := width ls
      have h2 := width lt
      have h3 := anchored S hs T ht
      exact ls.interval.trans ((show Icc (lo S) (hi S) = Icc (lo T) (hi T) by
        rw [show lo S = lo T by omega,show hi S = hi T by omega]).trans lt.interval.symm)
  rw [Nat.card_Icc] at aux
  exact ⟨H,hH,by omega⟩

theorem High.front (w : High F n m c) (he : (fronts F c).Nonempty) :
    ∃ H ∈ avoids F c, Line H 1 ∧ lo H = c+1 ∧
      (fronts F c).card ≤ H.card-m+1 := by
  obtain ⟨H,hH,hcard⟩ := w.lengths (fronts F c)
    (fun _ hs => mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1⟩)
    (fun _ hs _ ht => .inl ((mem_filter.mp hs).2.2.trans (mem_filter.mp ht).2.2.symm)) he
  obtain ⟨hH,hap,hlo⟩ := mem_filter.mp hH
  exact ⟨H,hH,w.line hH hap,hlo,hcard⟩

theorem High.back (w : High F n m c) (he : (backs F n c).Nonempty) :
    ∃ K ∈ avoids F c, Line K 1 ∧ hi K = n ∧
      (backs F n c).card ≤ K.card-m+1 := by
  obtain ⟨K,hK,hcard⟩ := w.lengths (backs F n c)
    (fun _ hs => mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1⟩)
    (fun _ hs _ ht => .inr ((mem_filter.mp hs).2.2.trans (mem_filter.mp ht).2.2.symm)) he
  obtain ⟨hK,hap,hhi⟩ := mem_filter.mp hK
  exact ⟨K,hK,w.line hK hap,hhi,hcard⟩

/-- The common points themselves shorten the two lists of endpoints.
Every front ends at or after the last common point. Every back starts
at or before the first common point. -/
theorem High.common (w : High F n m c) (hs : 2 ≤ (available F c n).card)
    (hH : H ∈ avoids F c) (hl : Line H 1) :
    (fronts F c).card + (backs F n c).card + 2*(available F c n).card ≤
      n - c.toNat + 3 := by
  let P := available F c n
  have hgrid := ReducedPairs.common_grid w.good w.inside w.point w.big hs
  have line : Line P (step P) := hgrid.1.line
  have h1 : (fronts F c).card ≤ (Icc (hi P) (n:ℤ)).card := by
    apply count_inj hi
    · intro S hS
      obtain ⟨ht,ha,_⟩ := mem_filter.mp hS
      exact mem_Icc.mpr ⟨le_hi ((mem_available.mp (hi_mem line.ne)).2 S ht),
        (w.right ht (w.line ht ha)).2.1⟩
    · intro S hS T hT he
      obtain ⟨hu,ha,hlo⟩ := mem_filter.mp hS
      obtain ⟨hv,hb,hlo'⟩ := mem_filter.mp hT
      exact (w.line hu ha).interval.trans ((show Icc (lo S) (hi S) = Icc (lo T) (hi T) by
        rw [hlo,hlo',he]).trans (w.line hv hb).interval.symm)
  have h2 : (backs F n c).card ≤ (Icc (c+1) (lo P)).card := by
    apply count_inj lo
    · intro S hS
      obtain ⟨ht,ha,_⟩ := mem_filter.mp hS
      have := (w.right ht (w.line ht ha)).1
      exact mem_Icc.mpr ⟨by omega,lo_le ((mem_available.mp (lo_mem line.ne)).2 S ht)⟩
    · intro S hS T hT he
      obtain ⟨hu,ha,hhi⟩ := mem_filter.mp hS
      obtain ⟨hv,hb,hhi'⟩ := mem_filter.mp hT
      exact (w.line hu ha).interval.trans ((show Icc (lo S) (hi S) = Icc (lo T) (hi T) by
        rw [hhi,hhi',he]).trans (w.line hv hb).interval.symm)
  rw [Int.card_Icc] at h1 h2
  have h3 := line.width
  have h4 : hi P ≤ n := (mem_board.mp (mem_available.mp (hi_mem line.ne)).1).2
  have h5 := mem_board.mp w.point
  have h6 : ((P.card : ℤ)-1)*2 ≤ ((P.card : ℤ)-1)*(step P:ℤ) := by
    have hp : 2 ≤ P.card := hs
    have he : 2 ≤ step P := hgrid.2
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h7 := (w.right hH hl).1
  have h8 : lo H ≤ lo P := lo_le ((mem_available.mp (lo_mem line.ne)).2 H hH)
  change (fronts F c).card + (backs F n c).card + 2*P.card ≤ _
  omega

/-- For one boundary interval H, spend m-2 of its edges on traces
containing an edge. The other traces cost at most N-|H|. -/
theorem High.single (w : High F n m c) (hH : H ∈ avoids F c) (hl : Line H 1) :
    (gaps F c).card + (H.card-m+1) ≤ n-1 := by
  let G := (gaps F c).filter fun S => (edges (S ∩ H)).Nonempty
  have sub : G ⊆ gaps F c := filter_subset ..
  have offH := off w.inside hH
  have hlim := w.lower H hH
  have ht := w.tall
  have hn := w.shorter
  have h0 : (gaps F c \ G).card + H.card ≤ n-1 := by
    apply no_edge_count w.good w.inside w.point w.lower w.tall sdiff_subset offH hl
    intro S hs x hx hy
    obtain ⟨h1,h2⟩ := edge_iff.mp hx
    obtain ⟨h3,h4⟩ := edge_iff.mp hy
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,x,
      edge_iff.mpr ⟨mem_inter.mpr ⟨h1,h3⟩,mem_inter.mpr ⟨h2,h4⟩⟩⟩)
  have hE := interval_edges hl
  let B := Icc (lo H) (lo H + (m:ℤ) - 3)
  have hcount : B.card = m-2 := by
    unfold B
    rw [Int.card_Icc]
    omega
  have hB : B ⊆ edges H := by
    intro z hz
    have h1 := mem_Icc.mp hz
    have h2 := width hl
    exact edge_iff.mpr ⟨hl.fills (lo_mem hl.ne) (hi_mem hl.ne)
      (by omega) (by omega) (by simp), hl.fills (lo_mem hl.ne) (hi_mem hl.ne)
      (by omega) (by omega) (by simp)⟩
  have trace : ∀ S ∈ G, Line (S ∩ H) 1 := by
    intro S hs
    obtain ⟨hs,x,hx⟩ := mem_filter.mp hs
    obtain ⟨ht',hbad⟩ := mem_crooked.mp hs
    have hne : S ≠ H := fun h => hbad (h.symm ▸ hl.ap)
    obtain ⟨d,hd⟩ := w.good (avoids_sub _ _ ht') (avoids_sub _ _ hH) hne
    obtain ⟨h1,h2⟩ := edge_iff.mp hx
    have hp := hd.pos
    have := hd.sep h1 h2 (by omega)
    exact (show d = 1 by omega) ▸ hd
  have hG : G.card ≤ B.card := by
    apply HeightCharge.charged w.good w.inside w.point sub offH trace
    intro S hs
    have h1 := interval_edges (trace S hs)
    have h2 := card_union_add_card_inter (edges (S ∩ H)) B
    have h3 := card_le_card (union_subset (edges_mono (show S ∩ H ⊆ H from inter_subset_right)) hB)
    have h4 := w.lower S (mem_crooked.mp (sub hs)).1
    omega
  have hsum := card_sdiff_add_card_eq_card sub
  omega

end
end Conjectures.Erdos272.Middle.HeightBase
