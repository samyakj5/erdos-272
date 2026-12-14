module

public import LeanNext.AvoidanceHeight

/-!
The single-interval case of the large-height argument for Proposition
pairs-pre in paper/tex/pairs.tex (following equation pairs-large).
For two common labels, row intersections with the interval either contain
a common adjacency or avoid all its adjacencies. In the first class the
private labels outside the common run have at most two incidences with
any one row of the second class.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSingle

open Finset WorstPoint AvoidanceHeight
open scoped Classical
noncomputable section

variable {n m d : ℕ} {F G : Family} {B H J S T : Block} {c x y : ℤ}

/-- Two progression traces agreeing on the interval between two distinct
common labels have equal steps. -/
theorem trace_line (hH : Line H 1) (hS : Line (S ∩ H) 1) (hJ : Line (J ∩ H) d)
    (h : AP (S ∩ J)) (hx : x ∈ S ∩ H) (hy : y ∈ S ∩ H)
    (hxJ : x ∈ J) (hyJ : y ∈ J) (hlt : x < y) : Line (S ∩ J) d := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hxS,hxH⟩ := mem_inter.mp hx
  obtain ⟨hyS,hyH⟩ := mem_inter.mp hy
  have xa : x ∈ S ∩ J := mem_inter.mpr ⟨hxS,hxJ⟩
  have ya : y ∈ S ∩ J := mem_inter.mpr ⟨hyS,hyJ⟩
  have xb : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
  have yb : y ∈ J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have ep := he.pos
  have dp := hJ.pos
  have el := he.sep xa ya hlt
  have dl := hJ.sep xb yb hlt
  have xe : x + (e : ℤ) ∈ J ∩ H := mem_inter.mpr
    ⟨(mem_inter.mp (he.next xa ya hlt)).2,hH.fills (z := x + (e : ℤ)) hxH hyH (by omega) (by omega) (by simp)⟩
  have xd : x + (d : ℤ) ∈ S ∩ J := mem_inter.mpr
    ⟨(mem_inter.mp (hS.fills (z := x + (d : ℤ)) hx hy (by omega) (by omega) (by simp))).1,
      (mem_inter.mp (hJ.next xb yb hlt)).1⟩
  have h₁ := he.sep xa xd (by omega)
  have h₂ := hJ.sep xb xe (by omega)
  exact (show e = d by omega) ▸ he

private theorem outer_pair (h : Line (S ∩ H) 1) (hx : x ∈ S ∩ H)
    (hy : y ∈ S ∩ H) (hlt : x < y) : x ∈ edges (S ∩ H) :=
  edge_iff.mpr ⟨hx,h.fills hx hy (by omega) (by omega) (by simp)⟩

/-- Each crooked row with interval trace supplies a private label outside
H. In another progression trace through the common labels, each side of
the anchor contributes at most one of these private labels. -/
theorem private_labels (hf : Good F) (sub : G ⊆ F) (inside : ∀ S ∈ G, S ⊆ B)
    (bad : ∀ S ∈ G, ¬ AP S) (hH : Line H 1) (ordinary : ∀ S ∈ G, Line (S ∩ H) 1)
    (hx : ∀ S ∈ G, x ∈ S ∩ H) (hy : ∀ S ∈ G, y ∈ S ∩ H) (hlt : x < y) :
    ∃ E : Block, E ⊆ B \ H ∧ E.card = G.card ∧
      ∀ J ∈ F, J ∉ G → AP (J ∩ H) → x ∈ J → y ∈ J →
        ((E ∩ J).filter (fun z => z < x)).card ≤ 1 ∧
        ((E ∩ J).filter (fun z => ¬ z < x)).card ≤ 1 := by
  let f (S : Block) := lo (S \ run S x)
  have eh (S : Block) (hs : S ∈ G) : x ∈ edges (S ∩ H) :=
    outer_pair (ordinary S hs) (hx S hs) (hy S hs) hlt
  have edge (S : Block) (hs : S ∈ G) : x ∈ edges S :=
    edges_mono inter_subset_left (eh S hs)
  have extra (S : Block) (hs : S ∈ G) : f S ∈ S ∧ f S ∉ run S x := by
    apply mem_sdiff.mp
    exact lo_mem (sdiff_nonempty.mpr (fun h =>
      (run_short (edge S hs) (bad S hs)).not_ge (card_le_card h)))
  have unique (S : Block) (hs : S ∈ G) (T : Block) (ht : T ∈ G) (hz : f S ∈ T) :
      S = T := by
    obtain ⟨h₁,h₂⟩ := edge_iff.mp (edge S hs)
    obtain ⟨h₃,h₄⟩ := edge_iff.mp (edge T ht)
    obtain ⟨h₅,h₆⟩ := extra S hs
    exact hf.unique (sub hs) (sub ht) h₁ h₂ h₅ h₃ h₄ hz (fun h => h₆ (mem_filter.mpr ⟨h₅,h⟩))
  refine ⟨G.image f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := extra S hs
    exact mem_sdiff.mpr ⟨inside S hs h₁, fun h =>
      h₂ (sub_run (ordinary S hs).ap inter_subset_left (eh S hs) (mem_inter.mpr ⟨h₁,h⟩))⟩
  · apply card_image_of_injOn
    intro S hs T ht e
    exact unique S hs T ht (e.symm ▸ (extra T ht).1)
  intro J hJ hn hAP h₁ h₂
  obtain ⟨d,hd⟩ := hAP
  have line (S : Block) (hs : S ∈ G) : Line (S ∩ J) d :=
    trace_line hH (ordinary S hs) hd
      (hf (sub hs) hJ (fun e => hn (e ▸ hs))) (hx S hs) (hy S hs) h₁ h₂ hlt
  have collide (z : ℤ) (hz : z ∈ G.image f ∩ J) (w : ℤ) (hw : w ∈ G.image f ∩ J)
      (hzw : (x ≤ z ∧ z ≤ w) ∨ (w ≤ z ∧ z ≤ x)) : z = w := by
    obtain ⟨hz',hzJ⟩ := mem_inter.mp hz
    obtain ⟨hw',hwJ⟩ := mem_inter.mp hw
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz'
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw'
    have xs : x ∈ S ∩ J := mem_inter.mpr ⟨(mem_inter.mp (hx S hs)).1,h₁⟩
    have xt : x ∈ T ∩ J := mem_inter.mpr ⟨(mem_inter.mp (hx T ht)).1,h₁⟩
    have zs : f S ∈ S ∩ J := mem_inter.mpr ⟨(extra S hs).1,hzJ⟩
    have wt : f T ∈ T ∩ J := mem_inter.mpr ⟨(extra T ht).1,hwJ⟩
    have xtl := lo_le xt
    have xtr := le_hi xt
    have wtl := lo_le wt
    have wtr := le_hi wt
    have zt : f S ∈ T ∩ J :=
      ((line T ht).mem_iff xt).mpr ⟨by omega,by omega,(line S hs).divides xs zs⟩
    exact congrArg f (unique S hs T ht (mem_inter.mp zt).1)
  constructor <;> apply card_le_one.mpr <;> intro z hz w hw
  · obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    rcases le_total w z with h | h
    · exact collide z hz w hw (.inr ⟨h,hz'.le⟩)
    exact (collide w hw z hz (.inr ⟨h,hw'.le⟩)).symm
  · obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    rcases le_total z w with h | h
    · exact collide z hz w hw (.inl ⟨le_of_not_gt hz',h⟩)
    exact (collide w hw z hz (.inl ⟨le_of_not_gt hw',h⟩)).symm

/-- A trace of nonunit step occupies at most the larger half of an interval. -/
theorem sparse_size (hH : Line H 1) (sub : S ⊆ H) (hs : Line S d) (hd : 2 ≤ d) :
    2*S.card ≤ H.card + 1 := by
  have hb := hH.width_ge (sub (lo_mem hs.ne)) (sub (hi_mem hs.ne))
  rw [hs.width, Nat.cast_one, mul_one] at hb
  have hp := card_pos.mpr hs.ne
  have hm := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ d by omega)
    (show (0 : ℤ) ≤ (S.card : ℤ) - 1 by omega)
  omega

private theorem label_bound {E D : Block} (sub : E ⊆ D \ H) (hJ : J ⊆ D)
    (h₁ : ((E ∩ J).filter (fun z => z < x)).card ≤ 1)
    (h₂ : ((E ∩ J).filter (fun z => ¬ z < x)).card ≤ 1) :
    E.card + (J \ H).card ≤ (D \ H).card + 2 := by
  have he := card_filter_add_card_filter_not (s := E ∩ J) (fun z => z < x)
  have hu : E ∪ (J \ H) ⊆ D \ H := union_subset sub (sdiff_subset_sdiff hJ Subset.rfl)
  have hi : E ∩ (J \ H) ⊆ E ∩ J :=
    fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_sdiff.mp (mem_inter.mp hz).2).1⟩
  have hcard := card_union_add_card_inter E (J \ H)
  have hsub := card_le_card hi
  have hu' := card_le_card hu
  omega

/-- The single interval comparison, for any ordinary avoider H. If there
is only one such interval, its whole contribution H.card - m + 1 can be
paid alongside the crooked rows and all common labels. -/
theorem single_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (hm : ∀ S ∈ avoids F c, m ≤ S.card)
    (ht : n+3 ≤ 2*m) (hH : H ∈ avoids F c) (hline : Line H 1)
    (hs : 2 ≤ (available F c n).card) :
    (gaps F c).card + (available F c n).card + (H.card - m + 1) ≤ n := by
  let P := available F c n
  let D := (board n).erase c
  have hD : D.card = n - 1 := by unfold D; rw [card_erase_of_mem hc,card_board]
  have hav (S : Block) (hS : S ∈ avoids F c) : P ⊆ S :=
    fun _ hz => (mem_available.mp hz).2 S hS
  have hsub : H ⊆ D := off hb hH
  have hK : (D \ H).card + H.card = n-1 := (card_sdiff_add_card_eq_card hsub).trans hD
  obtain ⟨hap,hstep⟩ := ReducedPairs.common_grid hf hb hc big hs
  have hP := sparse_size hline (hav H hH) hap.line hstep
  have hp : P.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs)
  have hxy : lo P < hi P := card_ge_two.mp hs
  have hx := lo_mem hp
  have hy := hi_mem hp
  have hsize := hm H hH
  let I := (gaps F c).filter (fun S => Line (S ∩ H) 1)
  let K := (gaps F c).filter (fun S => ¬ Line (S ∩ H) 1)
  have htotal : I.card + K.card = (gaps F c).card :=
    card_filter_add_card_filter_not (s := gaps F c) (fun S => Line (S ∩ H) 1)
  have subI : I ⊆ gaps F c := filter_subset ..
  have subK : K ⊆ gaps F c := filter_subset ..
  have gap : gaps F c ⊆ avoids F c := filter_subset ..
  have inF := gap.trans (avoids_sub F c)
  have htrace (S : Block) (hS : S ∈ gaps F c) : AP (S ∩ H) := by
    apply hf (inF hS) (avoids_sub F c hH)
    intro he
    exact (mem_crooked.mp hS).2 (he.symm ▸ hline.ap)
  have hnon (S : Block) (hS : S ∈ K) : 2 ≤ step (S ∩ H) := by
    have h := (htrace S (subK hS)).line
    have := h.pos
    by_contra! hlt
    exact (mem_filter.mp hS).2 ((show step (S ∩ H) = 1 by omega) ▸ h)
  obtain ⟨E,hE,hcount,hother⟩ := private_labels hf (subI.trans inF)
    (B := D) (fun _ h => off hb (gap (subI h)))
    (fun _ h => (mem_crooked.mp (subI h)).2) hline
    (fun _ h => (mem_filter.mp h).2)
    (fun _ h => mem_inter.mpr ⟨hav _ (gap (subI h)) hx,hav H hH hx⟩)
    (fun _ h => mem_inter.mpr ⟨hav _ (gap (subI h)) hy,hav H hH hy⟩) hxy
  change (gaps F c).card + P.card + (H.card - m + 1) ≤ n
  by_cases hex : K.Nonempty
  · obtain ⟨J,hJ⟩ := hex
    have hJg := subK hJ
    have hJa := gap hJg
    have hJi : J ∉ I := fun h => (mem_filter.mp hJ).2 (mem_filter.mp h).2
    obtain ⟨h₁,h₂⟩ := hother J (inF hJg) hJi (htrace J hJg) (hav J hJa hx) (hav J hJa hy)
    have hspace := label_bound hE (off hb hJa) h₁ h₂
    have hhalf := sparse_size hline inter_subset_right (htrace J hJg).line (hnon J hJ)
    have hparts := card_sdiff_add_card_inter J H
    have hlarge := hm J hJa
    have hedge : K.card + H.card ≤ n-1 := by
      apply no_edge_count hf hb hc hm ht subK hsub hline
      intro S hS z hz hzH
      obtain ⟨hz₁,hz₂⟩ := edge_iff.mp hz
      obtain ⟨hz₃,hz₄⟩ := edge_iff.mp hzH
      have hsep := (htrace S (subK hS)).line.sep (mem_inter.mpr ⟨hz₁,hz₃⟩)
        (mem_inter.mpr ⟨hz₂,hz₄⟩) (by omega)
      have := hnon S hS
      omega
    omega
  have hzero := not_nonempty_iff_eq_empty.mp hex
  have hzero' : K.card = 0 := by rw [hzero,card_empty]
  have hle := card_le_card hE
  omega

end
end Conjectures.Erdos272.Middle.HeightSingle
