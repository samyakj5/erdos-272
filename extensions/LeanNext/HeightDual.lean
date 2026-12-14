module

public import LeanNext.HeightSingle

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the large-height branch
and equation pairs-large. We strengthen the count when the union of two
ordinary avoiders covers the right side of the board. Two common points
force the two traces of a crooked avoider to agree in step. A trace of
nonunit step then uses so many positions on the left that at most half
the left side remains for the private labels of the unit-step traces.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightDual
open Finset WorstPoint AvoidanceHeight
open scoped Classical
noncomputable section

variable {n m d e : ℕ} {F : Family} {H K S T R E : Block} {x y c : ℤ}

private theorem compare_steps (a : Line (S ∩ H) d) (b : Line (S ∩ K) e)
    (k : Line K 1) (hx : x ∈ S ∩ H) (hy : y ∈ S ∩ H)
    (kx : x ∈ K) (ky : y ∈ K) (lt : x < y) : e ≤ d := by
  have hnext := a.next hx hy lt
  have pos := a.pos
  have sep := a.sep hx hy lt
  have second : x + d ∈ S ∩ K := mem_inter.mpr ⟨(mem_inter.mp hnext).1,
    k.fills kx ky (by omega) (by omega) (by simp)⟩
  have := b.sep (mem_inter.mpr ⟨(mem_inter.mp hx).1,kx⟩) second (by omega)
  omega

/-- Two ordinary windows containing two terms of S determine a single
progression on their union whenever both window traces are progressions. -/
theorem merge (h : Line H 1) (k : Line K 1) (a : AP (S ∩ H)) (b : AP (S ∩ K))
    (sx : x ∈ S) (sy : y ∈ S) (hx : x ∈ H) (hy : y ∈ H)
    (kx : x ∈ K) (ky : y ∈ K) (lt : x < y) : AP (S ∩ (H ∪ K)) := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  have eq := le_antisymm
    (compare_steps he hd h (mem_inter.mpr ⟨sx,kx⟩) (mem_inter.mpr ⟨sy,ky⟩) hx hy lt)
    (compare_steps hd he k (mem_inter.mpr ⟨sx,hx⟩) (mem_inter.mpr ⟨sy,hy⟩) kx ky lt)
  subst e
  have union : S ∩ (H ∪ K) = (S ∩ H) ∪ (S ∩ K) := by
    ext z
    simp only [mem_inter, mem_union]
    exact and_or_left
  rw [union]
  exact (hd.join he (mem_inter.mpr ⟨sx,hx⟩) (mem_inter.mpr ⟨sx,kx⟩)).ap

private theorem right_side (hb : Inside n F) (hc : c ∈ board n)
    (hH : H ∈ avoids F c) (h : Line H 1) (ha : lo H = c + 1)
    (hK : K ∈ avoids F c) (k : Line K 1) (kb : hi K = n)
    (hx : x ∈ H) (kx : x ∈ K) : H ∪ K = Icc (c+1) (n : ℤ) := by
  have cn := (mem_board.mp hc).2
  have upper := (mem_board.mp (hb (avoids_sub F c hH) (hi_mem h.ne))).2
  have lower : c < lo K := by
    by_contra! le
    exact (mem_avoids.mp hK).2
      (k.fills (lo_mem k.ne) (hi_mem k.ne) le (by omega) (by simp))
  have left := lo_le kx
  have right := le_hi hx
  ext z
  rw [mem_union, h.mem_iff (lo_mem h.ne), k.mem_iff (lo_mem k.ne), mem_Icc]
  simp only [Nat.cast_one, one_dvd, and_true]
  omega

private theorem no_edge (ap : AP (S ∩ R)) (nonunit : ¬ Line (S ∩ R) 1)
    (hx : x ∈ edges S) : x ∉ edges R := by
  intro hr
  obtain ⟨d,line⟩ := ap
  have pos := line.pos
  have sep := line.sep (mem_inter.mpr ⟨(edge_iff.mp hx).1,(edge_iff.mp hr).1⟩)
    (mem_inter.mpr ⟨(edge_iff.mp hx).2,(edge_iff.mp hr).2⟩) (by omega)
  exact nonunit ((show d = 1 by omega) ▸ line)

private theorem space (hE : E ⊆ (board n).erase c \ R) (hT : T ⊆ (board n).erase c)
    (meet : (E ∩ T).card ≤ 1) :
    E.card + T.card ≤ ((board n).erase c \ R).card + (T ∩ R).card + 1 := by
  let V := T \ (T ∩ R)
  have inside : V ⊆ (board n).erase c \ R := by
    intro z hz
    obtain ⟨zt, no⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hT zt, fun zr => no (mem_inter.mpr ⟨zt,zr⟩)⟩
  have overlap : E ∩ V ⊆ E ∩ T := by
    intro z hz
    obtain ⟨ze,zv⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨ze,(mem_sdiff.mp zv).1⟩
  have cap := card_le_card (union_subset hE inside)
  have common := (card_le_card overlap).trans meet
  have total := card_union_add_card_inter E V
  have rest : V.card + (T ∩ R).card = T.card := card_sdiff_add_card_eq_card inter_subset_left
  omega

theorem dual (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m)
    (hH : H ∈ avoids F c) (hline : Line H 1) (ha : lo H = c+1)
    (hK : K ∈ avoids F c) (kline : Line K 1) (kb : hi K = n)
    (hs : 2 ≤ (available F c n).card) :
    2 * (gaps F c).card ≤ 3 * (c-1).toNat + 1 := by
  let R := Icc (c+1) (n : ℤ)
  let x := lo (available F c n)
  let y := hi (available F c n)
  have common := (ReducedPairs.common_grid hf hb hc big hs).1.ne
  have hx := (mem_available.mp (lo_mem common)).2
  have hy := (mem_available.mp (hi_mem common)).2
  have xy : x < y := card_ge_two.mp hs
  have join : H ∪ K = R := right_side hb hc hH hline ha hK kline kb (hx H hH) (hx K hK)
  have xr : x ∈ R := join ▸ mem_union_left K (hx H hH)
  have yr : y ∈ R := join ▸ mem_union_left K (hy H hH)
  have line : Line R 1 := ap_Icc ((mem_Icc.mp xr).1.trans (mem_Icc.mp xr).2)
  have inside : R ⊆ (board n).erase c := by
    rw [← join]
    exact union_subset (off hb hH) (off hb hK)
  have bounds := mem_board.mp hc
  have rsize : (R.card : ℤ) = (n : ℤ) - c := by
    unfold R
    rw [Int.card_Icc]
    omega
  have left : ((board n).erase c \ R).card = (c-1).toNat := by
    rw [card_sdiff_of_subset inside, card_erase_of_mem hc, card_board]
    omega
  have sub : gaps F c ⊆ avoids F c := filter_subset ..
  have trace (S : Block) (hS : S ∈ gaps F c) : AP (S ∩ R) := by
    have inF := avoids_sub F c (sub hS)
    have bad := (mem_crooked.mp hS).2
    have sh := hf inF (avoids_sub F c hH) (fun eq => bad (eq.symm ▸ hline.ap))
    have sk := hf inF (avoids_sub F c hK) (fun eq => bad (eq.symm ▸ kline.ap))
    rw [← join]
    exact merge hline kline sh sk (hx S (sub hS)) (hy S (sub hS))
      (hx H hH) (hy H hH) (hx K hK) (hy K hK) xy
  let I := (gaps F c).filter fun S => Line (S ∩ R) 1
  let J := gaps F c \ I
  have Is : I ⊆ gaps F c := filter_subset ..
  have Js : J ⊆ gaps F c := fun _ h => (mem_sdiff.mp h).1
  have nonunit (S : Block) (hS : S ∈ J) : ¬ Line (S ∩ R) 1 :=
    fun h => (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨Js hS,h⟩)
  have split : J.card + I.card = (gaps F c).card := card_sdiff_add_card_eq_card Is
  have bound := no_edge_count hf hb hc hm ht Js inside line
    (fun S hS _ h => no_edge (trace S (Js hS)) (nonunit S hS) h)
  have isub := Is.trans sub
  obtain ⟨E,hE,labels,share⟩ := HeightSingle.private_labels (B := (board n).erase c) hf
    (isub.trans (avoids_sub F c)) (fun _ h => off hb (isub h))
    (fun _ h => (mem_crooked.mp (Is h)).2) line (fun _ h => (mem_filter.mp h).2)
    (fun S h => mem_inter.mpr ⟨hx S (isub h),xr⟩)
    (fun S h => mem_inter.mpr ⟨hy S (isub h),yr⟩) xy
  by_cases he : J.Nonempty
  · obtain ⟨T,hT⟩ := he
    have ta := sub (Js hT)
    have meet := (share T (avoids_sub F c ta) (mem_sdiff.mp hT).2
      (trace T (Js hT)) (hx T ta) (hy T ta)).1
    have lower : (E ∩ T).filter (fun z => z < x) = E ∩ T := by
      apply filter_true_of_mem
      intro z hz
      obtain ⟨zb,zr⟩ := mem_sdiff.mp (hE (mem_inter.mp hz).1)
      by_contra! ge
      exact zr (mem_Icc.mpr ⟨(mem_Icc.mp xr).1.trans ge, (mem_board.mp (mem_erase.mp zb).2).2⟩)
    rw [lower] at meet
    have room := space hE (off hb ta) meet
    obtain ⟨d,td⟩ := trace T (Js hT)
    have pos := td.pos
    have large : 2 ≤ d := by
      by_contra! low
      exact nonunit T hT ((show d = 1 by omega) ▸ td)
    have small := HeightSingle.sparse_size line inter_subset_right td large
    have size := hm T ta
    omega
  have few := card_le_card hE
  have none : J.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  omega

end
end Conjectures.Erdos272.Middle.HeightDual
