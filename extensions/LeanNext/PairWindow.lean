module

public import LeanNext.PairCells
public import Conjectures.Erdos272.ReserveGridFrame

/-!
The single-step bound (eq:pairs-window) of pairs.tex, lines 457–526,
with the short-cell deduction. We take the maximum over both through
extents at once. The empty through grid contributes zero. All prices
are integers, including the negative contributions of reservations.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairWindow
open Finset ReserveGrid PairCells
open scoped Classical
noncomputable section

variable {n m d u l r L : ℕ} {α p q β c x z g : ℤ}
  {G V : Pool} {F : Family} {B : Finset ℕ} {e : Pair}

/-- X and P(X) of (eq:pairs-window). -/
def active (α p q β : ℤ) : Block := Ico α p ∪ Ioc q β
def primitiveCount (X : Block) := (sift (pairs X)).card

theorem mem_active : x ∈ active α p q β ↔ Active α p q β x := by
  simp only [active, Active, mem_union, mem_Ico, mem_Ioc]

/-- The extreme intervals force a transversal with both points active
to have one point on each side of the common part. -/
theorem crossing (hw : ReserveGrid.Window G α p q β) (hx : Active α p q β x)
    (hz : Active α p q β z) (hlt : x < z) (ht : Transversal G x z) :
    Cross α p q β x z := by
  obtain ⟨s, hs, hap⟩ := hw.start
  obtain ⟨f, hf, hbq⟩ := hw.finish
  have h1 := ht s hs
  have h2 := ht f hf
  simp only [mem_Icc] at h1 h2
  unfold Active at hx hz
  unfold Cross
  omega

theorem active_count (hw : ReserveGrid.Window G α p q β) :
    primitiveCount (active α p q β) =
      (reserved G α p q β).card + (transversals G α p q β).card := by
  have h : sift (pairs (active α p q β)) =
      reserved G α p q β ∪ transversals G α p q β := by
    ext e
    rw [mem_sift, mem_pairs, mem_active, mem_active, mem_union, hw.mem_reserved,
      hw.mem_transversals]
    constructor
    · rintro ⟨⟨hx, hz, hlt⟩, hg⟩
      by_cases ht : Transversal G e.1 e.2
      · exact Or.inr ⟨hg, crossing hw hx hz hlt ht, ht⟩
      exact Or.inl ⟨hlt, hg, hx, hz, ht⟩
    rintro (⟨hlt, hg, hx, hz, _⟩ | ⟨hg, ⟨ha, hp, hq, hb⟩, _⟩)
    · exact ⟨⟨hx, hz, hlt⟩, hg⟩
    exact ⟨⟨Or.inl ⟨ha, hp⟩, Or.inr ⟨hq, hb⟩, hp.trans (hw.middle.trans_lt hq)⟩, hg⟩
  unfold primitiveCount
  rw [h, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hr ht =>
    (hw.mem_reserved.mp hr).2.2.2.2 (hw.mem_transversals.mp ht).2.2

/-- Only the positive positions up to the actual through extent r can
be used in both reservations. -/
theorem overlap (hw : ReserveGrid.Window G α p q β) (V : Pool) (l r : ℕ) :
    (bills V l r).card + (reserved G α p q β).card ≤
      (bills V l r ∪ reserved G α p q β).card +
      primitiveCount (active α p q β ∩ Icc 1 (r : ℤ)) := by
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add le_rfl ?_
  unfold primitiveCount
  apply card_le_card
  intro e he
  obtain ⟨hb, hr⟩ := mem_inter.mp he
  obtain ⟨hx, hz, _⟩ := mem_prim.mp (mem_filter.mp hb).1
  obtain ⟨hlt, hg, ax, az, _⟩ := hw.mem_reserved.mp hr
  have ha := hw.pos
  have hm := hw.middle
  have hp := hw.lower
  rw [mem_marks] at hx hz
  rw [mem_sift, mem_pairs, mem_inter, mem_inter, mem_active, mem_active,
    mem_Icc, mem_Icc]
  unfold Active at ax az ⊢
  exact ⟨⟨⟨ax, by omega⟩, ⟨az, by omega⟩, hlt⟩, hg⟩

/-- With positive prescribed reach g, the only remaining cell shorter
than three terms is [0,1]. -/
def throughCells (g : ℤ) (l r : ℕ) : Pool := (candidates g l r).erase (0,1)

theorem through_count (hg : 1 ≤ g) (hr : g ≤ r) (l : ℕ) :
    (throughCells g l r).card =
      (l + 1) * ((r : ℤ) - g + 1).toNat - (if g = 1 then 1 else 0) := by
  have hw : width g r = ((r : ℤ) - g + 1).toNat := by unfold width; omega
  unfold throughCells
  by_cases h : g = 1
  · have hv : (0,1) ∈ candidates g l r := by
      apply mem_rect.mpr
      dsimp
      omega
    rw [card_erase_of_mem hv, candidate_card, hw, ite_eq_left h]
  have hv : (0,1) ∉ candidates g l r := by
    intro he
    have := mem_rect.mp he
    dsimp at this
    omega
  rw [erase_eq_of_notMem hv, candidate_card, hw, ite_eq_right h, Nat.sub_zero]

/-- Unprotected primitive pairs occupy distinct missing through cells. -/
theorem through_missing (hv : Grid V l r) (hr : ∀ e ∈ V, g ≤ e.2) :
    prim l r \ bills V l r ⊆ throughCells g l r \ V := by
  intro e he
  obtain ⟨hb, hn, hx, _⟩ := hv.absent he
  obtain ⟨h1, h2⟩ := mem_box.mp hb
  have hy : g < e.2 := by
    obtain ⟨f, hf, hleft⟩ := hv.left
    have := hr f hf
    by_contra! h
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, f, hf, by omega⟩)
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, mem_rect.mpr ⟨h1, hy.le, h2.2⟩⟩, hn⟩
  rintro rfl
  exact (lt_irrefl _ hx)

theorem prim_zero : prim 0 0 = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨e, he⟩
  have := mem_marks.mp (mem_prim.mp he).1
  omega

/-- The through part of Z at the actual extents, including the empty case. -/
theorem through_bound (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (hr : ∀ e ∈ V, g ≤ e.2) (hu : 100 ≤ u) :
    u * V.card + 100 * (prim l r).card ≤
      u * (throughCells g l r).card + 100 * (bills V l r).card := by
  rcases hv with hf | ⟨rfl, rfl, rfl⟩
  · have hsub : V ⊆ throughCells g l r := by
      intro e he
      obtain ⟨hx, hy⟩ := mem_box.mp (hf.cells he)
      refine mem_erase.mpr ⟨?_, mem_rect.mpr ⟨hx, hr e he, hy.2⟩⟩
      rintro rfl
      have := hf.long _ he
      simp at this
    have h1 := card_le_card (through_missing hf hr)
    have h2 := card_sdiff_add_card_eq_card hsub
    have h3 := card_sdiff_add_card_eq_card
      (show bills V l r ⊆ prim l r from filter_subset ..)
    have h4 : V.card + (prim l r).card ≤
        (throughCells g l r).card + (bills V l r).card := by omega
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    have h5 := Nat.mul_le_mul_left v (card_le_card hsub)
    linarith only [h4, h5]
  simp [prim_zero]

/-- One choice of the two through extents in the maximum. -/
def throughTerm (u : ℕ) (g : ℤ) (X : Block) (l r : ℕ) : ℤ :=
  (u : ℤ) * (throughCells g l r).card - 100 * ((prim l r).card : ℤ) +
    100 * (primitiveCount (X ∩ Icc 1 (r : ℤ)) : ℤ)

/-- The outer zero comes from the empty through grid. The finite
supremum uses nonnegative parts, so it is zero on an empty range. -/
def throughMax (u L : ℕ) (g β : ℤ) (X : Block) : ℕ :=
  (Icc 0 L ×ˢ Icc g.toNat β.toNat).sup fun t =>
    (throughTerm u g X t.1 t.2).toNat

def awayTerm (u m d : ℕ) (B : Finset ℕ) (α p q β : ℤ) : ℤ :=
  (u : ℤ) * (ReserveGrid.rect α p q β).card - 100 * (primitiveCount (active α p q β) : ℤ) -
    ((u : ℤ) * (shortCells p q m).card - 100 * ((creditsAt p q m B d).card : ℤ))

def corrected (u m d L : ℕ) (B : Finset ℕ) (α p q β g : ℤ) : ℤ :=
  awayTerm u m d B α p q β + throughMax u L g β (active α p q β)

/-- Contribution of one unblocked step to (eq:pairs-budget).
The count of reservations uses the actual board pairs. -/
def contribution (F : Family) (c : ℤ) (u d : ℕ) (B : Finset ℕ)
    (α p q β : ℤ) (l r : ℕ) : ℤ :=
  (u : ℤ) * (((roots F c d).card : ℤ) + (visitors F c d).card) +
    100 * (((rowsAt F c B d α p q β l r).card : ℤ) -
      ((joint F c d α p q β l r).image (expandPair c d)).card)

theorem actual_price (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α p q β)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hu : 100 ≤ u)
    (hv : Grid (cells (roots F c d) c d) l r ∨
      (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0))
    (hr : ∀ e ∈ cells (roots F c d) c d, g ≤ e.2) (B : Finset ℕ) :
    contribution F c u d B α p q β l r ≤
      awayTerm u m d B α p q β + throughTerm u g (active α p q β) l r := by
  have h1 := window_deduction hf hb hc hd ha hw hm hu B l r
  have h2 := through_bound hv hr hu
  rw [(roots_slice F c d).count] at h2
  have h3 := active_count hw
  have h4 := overlap hw (cells (roots F c d) c d) l r
  unfold contribution
  rw [card_image_of_injective _ (pair_inj c hd)]
  unfold joint awayTerm throughTerm
  zify at h1 h2 h3 h4
  linarith only [h1, h2, h3, h4]

theorem full_overlap (ha : 0 < α) (hp : α ≤ p) (hm : p ≤ q) (hb : q ≤ β)
    (hr : β ≤ r) : active α p q β ∩ Icc 1 (r : ℤ) = active α p q β := by
  ext x
  simp only [mem_inter, mem_active, mem_Icc, Active]
  omega

/-- If r exceeds β then all active pairs, even after enlargement,
are in the positive overlap used in the estimate. -/
theorem enlarge (hw : ReserveGrid.Window G α p q β) (u m d l r : ℕ) (B : Finset ℕ) (g : ℤ) :
    awayTerm u m d B α p q β + throughTerm u g (active α p q β) l r ≤
      awayTerm u m d B α p q (max β (r : ℤ)) +
        throughTerm u g (active α p q (max β (r : ℤ))) l r := by
  rcases le_total (r : ℤ) β with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  have hr : ReserveGrid.rect α p q β ⊆ ReserveGrid.rect α p q (r : ℤ) := by
    intro e he
    obtain ⟨hx, hy, hz⟩ := mem_rect.mp he
    exact mem_rect.mpr ⟨hx, hy, hz.trans h⟩
  have hmul := Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (card_le_card hr)) (Int.natCast_nonneg u)
  unfold awayTerm throughTerm
  rw [full_overlap hw.pos hw.lower hw.middle hw.upper h,
    full_overlap hw.pos hw.lower hw.middle (hw.upper.trans h) (r := r) le_rfl]
  linarith only [hmul]

theorem through_zero (hg : 1 ≤ g) (u : ℕ) (X : Block) : throughTerm u g X 0 0 = 0 := by
  have h1 : throughCells g 0 0 = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨e, he⟩
    have := (mem_rect.mp (mem_erase.mp he).2).2
    omega
  have h2 : primitiveCount (X ∩ Icc 1 ((0 : ℕ) : ℤ)) = 0 := by
    unfold primitiveCount
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨e, he⟩
    have := mem_Icc.mp (mem_inter.mp (mem_pairs.mp (mem_sift.mp he).1).1).2
    omega
  rw [throughTerm, h1, prim_zero, h2, card_empty]
  simp

private theorem of_clip (h : x.toNat ≤ n) : x ≤ (n : ℤ) := by omega

private theorem clip_sup (hl : l ≤ L) (hr : g ≤ r) (hb : (r : ℤ) ≤ β)
    (f : ℕ → ℕ → ℤ) :
    f l r ≤ (((Icc 0 L ×ˢ Icc g.toNat β.toNat).sup
      (fun t => (f t.1 t.2).toNat) : ℕ) : ℤ) := by
  have he : (l, r) ∈ Icc 0 L ×ˢ Icc g.toNat β.toNat :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hl⟩, mem_Icc.mpr
      ⟨show g.toNat ≤ r by omega, show r ≤ β.toNat by omega⟩⟩
  exact of_clip (Finset.le_sup (s := Icc 0 L ×ˢ Icc g.toNat β.toNat)
    (f := fun t : ℕ × ℕ => (f t.1 t.2).toNat) he)

set_option maxHeartbeats 800000 in
theorem through_le_max (hl : l ≤ L) (hr : g ≤ r) (hb : (r : ℤ) ≤ β)
    (u : ℕ) (X : Block) : throughTerm u g X l r ≤ (throughMax u L g β X : ℤ) :=
  clip_sup hl hr hb (throughTerm u g X)

/-- Equation (eq:pairs-window) with the correction, for the true
extents l,r. The two through variables are eliminated from the right
side except for the allowed enlargement of β. -/
theorem window_bound (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α p q β)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hu : 100 ≤ u)
    (hv : Grid (cells (roots F c d) c d) l r ∨
      (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0))
    (hr : ∀ e ∈ cells (roots F c d) c d, g ≤ e.2)
    (hg : 1 ≤ g) (hl : l ≤ L) (B : Finset ℕ) :
    contribution F c u d B α p q β l r ≤
      corrected u m d L B α p q (max β (r : ℤ)) g := by
  apply (actual_price hf hb hc hd ha hw hm hu hv hr B).trans
  apply (enlarge hw u m d l r B g).trans
  unfold corrected
  refine add_le_add le_rfl ?_
  rcases hv with hv | ⟨_, rfl, rfl⟩
  · obtain ⟨e, he, her⟩ := hv.right
    exact through_le_max hl ((hr e he).trans_eq her) (le_max_right ..) _ _
  rw [through_zero hg]
  exact Int.natCast_nonneg _

/-- Available left and right extents on the step-d grid. -/
def leftLimit (c : ℤ) (d : ℕ) : ℕ := (c - 1).toNat / d
def rightLimit (n : ℕ) (c : ℤ) (d : ℕ) : ℕ := ((n : ℤ) - c).toNat / d

theorem right_limit (hd : 0 < d) (hx : 0 ≤ x) (hb : pix c d x ≤ n) :
    x ≤ (rightLimit n c d : ℤ) := by
  have h : x.toNat ≤ rightLimit n c d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul, Int.toNat_of_nonneg hx, mul_comm]
    unfold pix at hb
    omega
  omega

theorem root_limits (hb : Inside n F) (hd : 0 < d)
    (hv : Grid (cells (roots F c d) c d) l r ∨
      (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0)) :
    l ≤ leftLimit c d ∧ r ≤ rightLimit n c d := by
  rcases hv with hgrid | ⟨_, rfl, rfl⟩
  · have sub : roots F c d ⊆ F := (roots_sub _ _ _).trans (step_sub Subset.rfl d)
    obtain ⟨hl, hr, _⟩ := (roots_slice F c d).bounds (hb.sub sub) hgrid
    refine ⟨?_, Int.ofNat_le.mp (right_limit hd (Int.natCast_nonneg r) hr)⟩
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul, mul_comm]
    rw [pix, mul_neg] at hl
    omega
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The window ranges of pairs.tex 354–364 and 479–494. -/
structure Feasible (m R : ℕ) (α p q β g : ℤ) : Prop where
  pos : 1 ≤ α
  lower : α ≤ p
  reach : p ≤ g
  middle : g ≤ q
  upper : q ≤ β
  bound : β ≤ R
  firstSize : (m : ℤ) ≤ q - α + 1
  lastSize : (m : ℤ) ≤ β - p + 1

theorem feasible (hb : Inside n F) (hd : 0 < d) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α p q β)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hg : p ≤ g) (hg' : g ≤ q)
    (hr : r ≤ rightLimit n c d) :
    Feasible m (rightLimit n c d) α p q (max β (r : ℤ)) g := by
  have hpos := hw.pos
  have hlo := hw.lower
  have hmid := hw.middle
  have hup := hw.upper
  have hbig := visitor_lengths ha hm
  obtain ⟨a, ha', haq⟩ := hw.finish
  obtain ⟨b, hb', hbp⟩ := hw.start
  have h1 := mem_rect.mp (hw.cells ha')
  have h2 := mem_rect.mp (hw.cells hb')
  have h3 := hbig a ha'
  have h4 := hbig b hb'
  have hβ : β ≤ (rightLimit n c d : ℤ) := by
    obtain ⟨e, he, heβ⟩ := hw.last
    obtain ⟨S, hS, rfl⟩ := mem_image.mp he
    have hs := visitors_sub F c d hS
    have L := byStep_line (F := F) Subset.rfl hs
    have h := (mem_board.mp (hb (step_sub Subset.rfl d hs) (hi_mem L.ne))).2
    rw [← ((ha S hs).endpoints L).2, heβ] at h
    exact right_limit hd (by omega) h
  refine ⟨by omega, hlo, hg, hg', hup.trans (le_max_left ..),
    max_le hβ (Int.ofNat_le.mpr hr), by omega, ?_⟩
  have := le_max_left β (r : ℤ)
  omega

/-- Existence of a legal window and a bounded contribution for each
aligned nonempty step. No prescribed through extent or reach is needed.
The general theorem window_bound allows any stronger justified reach. -/
theorem aligned_window (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d) (hr : Right F c)
    (hne : (visitors F c d).Nonempty)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hu : 100 ≤ u) (B : Finset ℕ) :
    ∃ α p q β l r,
      ReserveGrid.Window (cells (visitors F c d) c d) α p q β ∧
      (Grid (cells (roots F c d) c d) l r ∨
        (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0)) ∧
      Feasible m (rightLimit n c d) α p q (max β (r : ℤ)) p ∧
      contribution F c u d B α p q β l r ≤
        corrected u m d (leftLimit c d) B α p q (max β (r : ℤ)) p := by
  obtain ⟨α, p, q, β, hw⟩ := ha.window hf hr hne
  obtain ⟨l, r, hv, _⟩ := root_bounds hb hc d
  obtain ⟨hl, hr'⟩ := root_limits hb hd hv
  have h := feasible hb hd ha hw hm le_rfl hw.middle hr'
  exact ⟨α, p, q, β, l, r, hw, hv, h,
    window_bound hf hb hc hd ha hw hm hu hv (ha.reach hf hw) (h.pos.trans h.lower) hl B⟩

end
end Conjectures.Erdos272.Middle.PairWindow
