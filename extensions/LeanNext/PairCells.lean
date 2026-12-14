module

public import Conjectures.Erdos272.ReserveGridModuli

/-!
Lemma pairs-cells and the short-cell deduction after (eq:pairs-window),
pairs.tex 354–439 and 503–526. The endpoint library supplies the crossing
certificate and its uniqueness. Here we obtain a single injective function
on the original family, keep the maximal unblocked step, and prove the
extra saving for intervals too short to be avoiders.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PairCells
open Finset ReserveGrid
open scoped Classical
noncomputable section

variable {n m d l r u : ℕ} {α p q β c x z : ℤ} {F A : Family} {S : Block}
  {G K : Pool} {B : Finset ℕ} {e : Pair}

/-- After sorting by the largest unblocked step, all larger private pairs
in this row have blocked steps. B can be any finite list of obstructions. -/
def LargerBlocked (S : Block) (c : ℤ) (d : ℕ) (B : Finset ℕ) : Prop :=
  ∀ e, Free S c e → d < spanStep c e → Blocked B (spanStep c e)

/-- Rows remaining after private pairs outside the reservations have been
used. K consists of the reserved board pairs at step d. -/
def assigned (F : Family) (c : ℤ) (B : Finset ℕ) (d : ℕ) (K : Pool) : Family :=
  (source F c).filter fun S =>
    (∃ e, Free S c e ∧ spanStep c e = d) ∧ ¬ Blocked B d ∧
    (∀ e, Free S c e → spanStep c e = d → e ∈ K) ∧ LargerBlocked S c d B

/-- Each nonexceptional remaining row has an assigned step. -/
theorem assign_max (hs : S ∈ source F c) (R : ℕ → Pool)
    (hex : ∃ e, Free S c e ∧ ¬ Blocked B (spanStep c e))
    (hr : ∀ e, Free S c e → ¬ Blocked B (spanStep c e) → e ∈ R (spanStep c e)) :
    ∃ d, 0 < d ∧ S ∈ assigned F c B d (R d) := by
  let U := (links c S).filter fun e => Free S c e ∧ ¬ Blocked B (spanStep c e)
  obtain ⟨f, hf, hb⟩ := hex
  have hne : U.Nonempty := ⟨f, mem_filter.mpr ⟨hf.1, hf, hb⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image U (spanStep c) hne
  obtain ⟨hl, hfree, hclear⟩ := mem_filter.mp ha
  have hpos : 0 < spanStep c a := by
    have hx := (mem_links.mp hl).2.2.1
    have hdiv : (spanStep c a : ℤ) ∣ a.1 - c := Int.gcd_dvd_left _ _
    by_contra! hzero
    rw [show spanStep c a = 0 by omega] at hdiv
    simp only [Nat.cast_zero, zero_dvd_iff] at hdiv
    omega
  refine ⟨spanStep c a, hpos, mem_filter.mpr ⟨hs, ⟨a, hfree, rfl⟩, hclear, ?_, ?_⟩⟩
  · intro b hfree' he
    rw [← he]
    exact hr b hfree' (by rwa [he])
  intro b hfree' hlt
  by_contra hn
  exact hlt.not_ge (hmax b (mem_filter.mpr ⟨hfree'.1, hfree', hn⟩))

theorem assigned_unique {D : ℕ} {L : Pool} (ha : S ∈ assigned F c B d K)
    (hb : S ∈ assigned F c B D L) : d = D := by
  obtain ⟨_, ⟨e, he, hed⟩, hd, _, hmax⟩ := mem_filter.mp ha
  obtain ⟨_, ⟨f, hf, hfD⟩, hD, _, hmax'⟩ := mem_filter.mp hb
  rcases lt_trichotomy d D with h | h | h
  · have hblocked := hmax f hf (by omega)
    rw [hfD] at hblocked
    exact (hD hblocked).elim
  · exact h
  have hblocked := hmax' e he (by omega)
  rw [hed] at hblocked
  exact (hd hblocked).elim

theorem assigned_sub (slot : Slot n F c d K A) : assigned F c B d K ⊆ A := by
  intro T ht
  obtain ⟨hs, ⟨f, hf, he⟩, _, hsame, _⟩ := mem_filter.mp ht
  exact slot.captures T hs ⟨f, hsame f hf he, hf⟩ hsame

/-- Actual injective payment map for Lemma pairs-cells. The codomain
spare omits both the actual intervals and all primitive transversal cells.
The certificate is retained to identify which short cells may be used. -/
theorem row_injection (hf : Good F) (hd : 0 < d)
    (hw : ReserveGrid.Window G α p q β)
    (ht : A ⊆ trapped F c d G α p q β) :
    ∃ f : Block → Pair, Set.InjOn f (↑A : Set Block) ∧
      ∀ S ∈ A, f S ∈ spare G α p q β ∧
        ∃ x z, Certificate G α p q β (project c d S) x z ∧ payment G x z = f S := by
  have hsub : A ⊆ F := fun _ h => (mem_source.mp (mem_filter.mp (ht h)).1).1
  have hstar : Star A c := fun _ h => (mem_source.mp (mem_filter.mp (ht h)).1).2.1
  have hp := project_private (hf.sub hsub) hstar hd
  have ex (T : Block) : ∃ e : Pair, T ∈ A → e ∈ spare G α p q β ∧
      ∃ x z, Certificate G α p q β (project c d T) x z ∧ payment G x z = e := by
    by_cases hT : T ∈ A
    · have t : Trap G α p q β (project c d T) := (mem_filter.mp (ht hT)).2
      obtain ⟨x, z, cert⟩ := t.cert hw
      exact ⟨_, fun _ => ⟨cert.spare t hw, x, z, cert, rfl⟩⟩
    exact ⟨(0, 0), fun h => (hT h).elim⟩
  choose f h using ex
  refine ⟨f, ?_, h⟩
  intro T hT U hU he
  obtain ⟨x, z, tx, hx⟩ := (h T hT).2
  obtain ⟨y, w, uy, hy⟩ := (h U hU).2
  exact tx.unique hw hp hT hU uy (hx.trans (he.trans hy.symm))

/-- The two-dimensional band immediately after (eq:pairs-window).
The coordinates p and q are the paper's i and j. -/
def shortCells (p q : ℤ) (m : ℕ) : Pool :=
  (Icc (q - m + 2) p ×ˢ Icc q (p + m - 2)).filter fun e => e.2 ≤ e.1 + m - 2

theorem mem_short :
    e ∈ shortCells p q m ↔ q - m + 2 ≤ e.1 ∧ e.1 ≤ p ∧ q ≤ e.2 ∧ e.2 ≤ e.1 + m - 2 := by
  simp only [shortCells, mem_filter, mem_product, mem_Icc]
  omega

def LongEnough (G : Pool) (m : ℕ) : Prop :=
  ∀ e ∈ G, e.1 + m ≤ e.2 + 1

theorem short_sub (hw : ReserveGrid.Window G α p q β) (hm : LongEnough G m) :
    shortCells p q m ⊆ rect α p q β \ G := by
  obtain ⟨a, ha, haq⟩ := hw.finish
  obtain ⟨b, hb, hbp⟩ := hw.start
  have h₁ := mem_rect.mp (hw.cells ha)
  have h₂ := mem_rect.mp (hw.cells hb)
  have h₃ := hm a ha
  have h₄ := hm b hb
  intro r hr
  have hh := mem_short.mp hr
  refine mem_sdiff.mpr ⟨mem_rect.mpr (by omega), ?_⟩
  intro h
  have := hm r h
  omega

theorem short_empty (hm : LongEnough G m) (he : e ∈ shortCells p q m) :
    ¬ ContainsCell G e := by
  rintro ⟨r, hr, hl, hu⟩
  have := hm r hr
  have := mem_short.mp he
  omega

/-- Exactly the indicator for the possible 100-unit credit on a short cell. -/
def Credit (B : Finset ℕ) (d : ℕ) (e : Pair) : Prop :=
  Int.gcd (e.1-1) (e.2+1) = 1 ∨
    Blocked B (d * Int.gcd (e.1-1) (e.2+1)) ∨ e = (3,5)

def creditsAt (p q : ℤ) (m : ℕ) (B : Finset ℕ) (d : ℕ) : Pool :=
  (shortCells p q m).filter (Credit B d)

private theorem primitive_credit (he : Int.gcd x z = 1) :
    Credit B d (inner (x,z)) := by
  left
  simpa only [inner, add_sub_cancel_right, sub_add_cancel] using he

/-- A short cell cannot be the outer payment. For an inner payment,
lifting the pair back to the board multiplies its gcd by d. -/
theorem payment_credit (hw : ReserveGrid.Window G α p q β) (hm : LongEnough G m)
    (hd : 0 < d) (hl : LargerBlocked S c d B)
    (cert : Certificate G α p q β (project c d S) x z)
    (he : payment G x z ∈ shortCells p q m) : Credit B d (payment G x z) := by
  by_cases ht : Transversal G x z
  · rw [payment, ite_eq_left ht]
    rcases cert.original with hn | ⟨h₂, h₆, _, _⟩
    · have hc := cert.cross
      unfold Cross at hc
      have := hw.pos
      have := hw.middle
      have hf := Free.project hd cert.first cert.last (by omega) (by omega) hn
      have hs : spanStep c (expandPair c d (x,z)) = d * Int.gcd x z := by
        simp [spanStep, expandPair, pix, Int.gcd_mul_left]
      have hg : 1 < Int.gcd x z := by
        have hne := cert.trans ht
        have hdiv := Int.gcd_dvd_left x z
        by_contra! hle
        rw [show Int.gcd x z = 0 by omega] at hdiv
        simp only [Nat.cast_zero, zero_dvd_iff] at hdiv
        omega
      have hmore : d < spanStep c (expandPair c d (x,z)) := by
        rw [hs]
        simpa using Nat.mul_lt_mul_of_pos_left hg hd
      have hblocked := hl _ hf hmore
      rw [hs] at hblocked
      right
      left
      simpa only [inner, add_sub_cancel_right, sub_add_cancel] using hblocked
    right
    right
    rw [h₂, h₆]
    decide
  rw [payment, ite_eq_right ht] at he
  exact False.elim (short_empty hm he (hw.inside_cell cert.cross ht))

/-- A short cell without the credit is neither an actual interval nor
an inner cell withheld for a primitive transversal. -/
theorem short_forbidden_sub (hw : ReserveGrid.Window G α p q β) (hm : LongEnough G m)
    (B : Finset ℕ) (d : ℕ) :
    shortCells p q m \ creditsAt p q m B d ⊆ spare G α p q β := by
  intro f hf
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hf
  refine mem_sdiff.mpr ⟨short_sub hw hm hs, ?_⟩
  intro hit
  obtain ⟨⟨x, z⟩, he, rfl⟩ := mem_image.mp hit
  apply hn
  exact mem_filter.mpr ⟨hs, primitive_credit (hw.mem_transversals.mp he).1⟩

/-- Refined assignment including the exclusion of short cells with no credit. -/
theorem step_injection (hf : Good F) (hd : 0 < d)
    (hw : ReserveGrid.Window G α p q β) (hm : LongEnough G m)
    (ht : A ⊆ trapped F c d G α p q β) (hmax : ∀ S ∈ A, LargerBlocked S c d B) :
    ∃ f : Block → Pair, Set.InjOn f (↑A : Set Block) ∧
      ∀ S ∈ A, f S ∈ spare G α p q β \ (shortCells p q m \ creditsAt p q m B d) := by
  obtain ⟨f, hinj, hpaid⟩ := row_injection hf hd hw ht
  refine ⟨f, hinj, ?_⟩
  intro S hS
  obtain ⟨hsp, x, z, cert, he⟩ := hpaid S hS
  refine mem_sdiff.mpr ⟨hsp, ?_⟩
  intro hbad
  obtain ⟨hsh, hno⟩ := mem_sdiff.mp hbad
  apply hno
  refine mem_filter.mpr ⟨hsh, ?_⟩
  rw [← he] at hsh ⊢
  exact payment_credit hw hm hd (hmax S hS) cert hsh

/-- The exact short-cell deduction of pairs.tex 507–524. The term
100 times the transversal count stays on the left, even if some of
the transversal cells are short. -/
theorem short_weight (hf : Good F) (hd : 0 < d)
    (hw : ReserveGrid.Window G α p q β) (hm : LongEnough G m)
    (ht : A ⊆ trapped F c d G α p q β) (hmax : ∀ S ∈ A, LargerBlocked S c d B)
    (hu : 100 ≤ u) :
    u * G.card + 100 * (A.card + (transversals G α p q β).card) +
      u * (shortCells p q m).card ≤
      u * (rect α p q β).card + 100 * (creditsAt p q m B d).card := by
  obtain ⟨f, hinj, hpaid⟩ := step_injection hf hd hw hm ht hmax
  have hcard := count_inj f hpaid (fun _ hs _ ht' he => hinj hs ht' he)
  have hfree := card_sdiff_add_card_eq_card (short_forbidden_sub hw hm B d)
  have hcredit := card_sdiff_add_card_eq_card
    (show creditsAt p q m B d ⊆ shortCells p q m from filter_subset ..)
  have htotal := hw.spare_card
  have ha := card_le_card (short_sub hw hm)
  have hb := card_sdiff_add_card_eq_card hw.cells
  have h1 : G.card + (shortCells p q m).card ≤ (rect α p q β).card := by omega
  have h2 : G.card + A.card + (transversals G α p q β).card + (shortCells p q m).card ≤
      (rect α p q β).card + (creditsAt p q m B d).card := by omega
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h3 := Nat.mul_le_mul_left v h1
  linarith only [h2, h3]

/-- No condition that c lies in a visitor is needed for the width identity. -/
theorem visitor_lengths (ha : Aligned F c d) (hm : ∀ I ∈ avoids F c, m ≤ I.card) :
    LongEnough (cells (visitors F c d) c d) m := by
  intro e he
  obtain ⟨I, hI, rfl⟩ := mem_image.mp he
  obtain ⟨ht, hn⟩ := mem_avoids.mp hI
  have L := byStep_line (F := F) Subset.rfl ht
  have hcard := hm I (mem_avoids.mpr ⟨step_sub Subset.rfl d ht, hn⟩)
  have hlen : (cell c d I).2 - (cell c d I).1 = (I.card : ℤ) - 1 := by
    have hw := L.width
    have ep := (ha I ht).endpoints L
    rw [← ep.2, ← ep.1, pix, pix] at hw
    apply mul_right_cancel₀ (show (d : ℤ) ≠ 0 by have := L.pos; omega)
    linarith
  omega

/-- Both sorts of reservations are included, in board coordinates. -/
def rowsAt (F : Family) (c : ℤ) (B : Finset ℕ) (d : ℕ) (α p q β : ℤ) (l r : ℕ) :
    Family :=
  assigned F c B d ((joint F c d α p q β l r).image (expandPair c d))

theorem rows_max (S : Block) (hs : S ∈ rowsAt F c B d α p q β l r) :
    LargerBlocked S c d B := (mem_filter.mp hs).2.2.2.2

/-- The corrected rectangle for the given family and step. -/
theorem window_deduction (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hd : 0 < d) (ha : Aligned F c d)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α p q β)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (hu : 100 ≤ u) (B : Finset ℕ) (l r : ℕ) :
    u * (visitors F c d).card +
      100 * ((rowsAt F c B d α p q β l r).card +
        (transversals (cells (visitors F c d) c d) α p q β).card) +
      u * (shortCells p q m).card ≤
      u * (rect α p q β).card + 100 * (creditsAt p q m B d).card := by
  have ht : rowsAt F c B d α p q β l r ⊆
      trapped F c d (cells (visitors F c d) c d) α p q β :=
    assigned_sub (mixed_slot hf hb hc hd ha hw l r)
  have h := short_weight hf hd hw (visitor_lengths ha hm) ht
    (fun T hT => rows_max T hT) hu
  rw [ha.card_visitors] at h
  exact h

/-- Lemma pairs-cells in the ordinary (step one) window, directly on
the original rows. The first injection occupies the actual avoider cells.
The second lands in spare cells, hence is disjoint from the first. -/
theorem ordinary_injection (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hr : Right F c) (hne : (visitors F c 1).Nonempty)
    (hm : ∀ I ∈ avoids F c, m ≤ I.card) (B : Finset ℕ) (l r : ℕ) :
    ∃ α p q β, ReserveGrid.Window (cells (visitors F c 1) c 1) α p q β ∧
      Set.InjOn (cell c 1) (↑(visitors F c 1) : Set Block) ∧
      ∃ f : Block → Pair, Set.InjOn f (↑(rowsAt F c B 1 α p q β l r) : Set Block) ∧
        ∀ S ∈ rowsAt F c B 1 α p q β l r,
          f S ∈ spare (cells (visitors F c 1) c 1) α p q β \
            (shortCells p q m \ creditsAt p q m B 1) := by
  have ha : Aligned F c 1 := fun _ _ => by simp [OnGrid]
  obtain ⟨α, p, q, β, hw⟩ := ha.window hf hr hne
  have ht : rowsAt F c B 1 α p q β l r ⊆
      trapped F c 1 (cells (visitors F c 1) c 1) α p q β :=
    assigned_sub (mixed_slot hf hb hc Nat.one_pos ha hw l r)
  refine ⟨α, p, q, β, hw, ?_, step_injection hf Nat.one_pos hw (visitor_lengths ha hm)
    ht (fun T hT => rows_max T hT)⟩
  exact card_image_iff.mp ha.card_visitors

end
end Conjectures.Erdos272.Middle.PairCells
