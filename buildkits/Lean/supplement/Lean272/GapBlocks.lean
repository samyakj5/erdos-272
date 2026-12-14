module

public import Conjectures.Erdos272.Spine

/-! The ordered-block argument in large.tex, Lemma lg:denominator.
Positions and block labels start at zero. No interval hypothesis on X is needed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GapBlocks
open Finset
noncomputable section
open scoped Classical

/-- The first index where a nondecreasing block label trails the position
is the second of two consecutive positions in the specified block. -/
theorem firstDrop (f : ℕ → ℕ) {j : ℕ}
    (hmono : ∀ t < j, f t ≤ f (t + 1)) (hend : f j < j) :
    ∃ i < j, f i = i ∧ f (i + 1) = i ∧ ∀ t ≤ i, t ≤ f t := by
  have h : ∃ t, f t < t := ⟨j, hend⟩
  let k := Nat.find h
  have hkt : f k < k := Nat.find_spec h
  have hkj : k ≤ j := Nat.find_min' h hend
  have hpre (t : ℕ) (ht : t < k) : t ≤ f t :=
    Nat.le_of_not_lt (Nat.find_min h ht)
  let i := k - 1
  have hi : i < k := by dsimp [i]; omega
  have hki : k = i + 1 := by dsimp [i]; omega
  have hp := hpre i hi
  have hm := hmono i (by omega)
  rw [hki] at hkt
  exact ⟨i, by omega, by omega, by omega, fun t ht => hpre t (by omega)⟩

def term (a : ℤ) (d i : ℕ) : ℤ := a + (i : ℤ) * d

theorem term_next (a : ℤ) (d i : ℕ) :
    term a d (i + 1) = term a d i + d := by
  simp [term, add_mul, add_assoc]

theorem term_lt (a : ℤ) {d : ℕ} (hd : 0 < d) (i : ℕ) :
    term a d i < term a d (i + 1) := by
  rw [term_next]
  omega

/-- Ordered labels on X. Empty blocks are allowed. -/
structure Ordered (X : Block) (j : ℕ) (c : ℤ → ℕ) : Prop where
  bound : ∀ x ∈ X, c x < j
  mono : ∀ x ∈ X, ∀ y ∈ X, x < y → c x ≤ c y

theorem adjacent {X : Block} {j d : ℕ} {c : ℤ → ℕ} {a : ℤ}
    (hc : Ordered X j c) (hd : 0 < d) (hs : seqAP a d (j + 1) ⊆ X) :
    ∃ i < j, c (term a d i) = i ∧ c (term a d (i + 1)) = i := by
  have hm (t : ℕ) (ht : t ≤ j) : term a d t ∈ X :=
    hs (mem_seqAP.mpr ⟨t, by omega, rfl⟩)
  obtain ⟨i, hi, h₁, h₂, _⟩ := firstDrop (fun t => c (term a d t))
    (fun t ht => hc.mono _ (hm t ht.le) _ (hm (t + 1) ht) (term_lt a hd t))
    (hc.bound _ (hm j le_rfl))
  exact ⟨i, hi, h₁, h₂⟩

def code (a : ℤ) (d i : ℕ) : Block := {term a d i, term a d (i + 1)}

/-- Decode the start, step and assigned position from the unordered pair.
The index comes from the common block, not from a separate choice of index. -/
def decode (c : ℤ → ℕ) (P : Block) : ℤ × ℕ × ℕ :=
  (lo P - (c (lo P) : ℤ) * (hi P - lo P), (hi P - lo P).toNat, c (lo P))

theorem decode_code {a : ℤ} {d i : ℕ} {c : ℤ → ℕ}
    (hd : 0 < d) (hc : c (term a d i) = i) :
    decode c (code a d i) = (a, d, i) := by
  have hx : term a d i ∈ code a d i := by simp [code]
  have hy : term a d (i + 1) ∈ code a d i := by simp [code]
  have hne : (code a d i).Nonempty := ⟨_, hx⟩
  have hxy := term_lt a hd i
  have hl : lo (code a d i) = term a d i := by
    have h := lo_mem hne
    have he := lo_le hx
    rw [code, mem_insert, mem_singleton] at h
    unfold code at he ⊢
    omega
  have hr : hi (code a d i) = term a d (i + 1) := by
    have h := hi_mem hne
    have he := le_hi hy
    rw [code, mem_insert, mem_singleton] at h
    unfold code at he ⊢
    omega
  have hdiff : term a d (i + 1) - term a d i = (d : ℤ) := by
    rw [term_next]
    omega
  rw [decode, hl, hr, hc, hdiff]
  simp [term]

/-- With the length recorded, even the chosen positions are recovered. -/
theorem encoding_injective {a b : ℤ} {d e i r j k : ℕ} {c : ℤ → ℕ}
    (hd : 0 < d) (he : 0 < e)
    (hi : c (term a d i) = i) (hr : c (term b e r) = r)
    (h : (j + 1, code a d i) = (k + 1, code b e r)) :
    (a, d, j, i) = (b, e, k, r) := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hp := congrArg (decode c) h₂
  rw [decode_code hd hi, decode_code he hr] at hp
  obtain ⟨rfl, h₃⟩ := Prod.mk.inj hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
  rw [show j = k by omega]

def slots (X : Block) (c : ℤ → ℕ) : Family :=
  (X.powersetCard 2).filter fun P => ∀ x ∈ P, ∀ y ∈ P, c x = c y

def progressions (X : Block) (j : ℕ) : Family :=
  (X.powersetCard (j + 1)).filter AP

/-- For fixed length the image of the within-block pairs covers all APs. -/
theorem card_le_slots {X : Block} {j : ℕ} {c : ℤ → ℕ} (hc : Ordered X j c) :
    (progressions X j).card ≤ (slots X c).card := by
  let read (P : Block) := seqAP (decode c P).1 (decode c P).2.1 (j + 1)
  suffices progressions X j ⊆ (slots X c).image read from
    (card_le_card this).trans card_image_le
  intro S hS
  obtain ⟨hp, hA⟩ := mem_filter.mp hS
  obtain ⟨hs, hn⟩ := mem_powersetCard.mp hp
  obtain ⟨a, d, n, hd, _, rfl⟩ := (ap_iff S).mp hA
  rw [seqAP_card a hd] at hn
  subst n
  obtain ⟨i, hi, h₁, h₂⟩ := adjacent hc hd hs
  refine mem_image.mpr ⟨code a d i, ?_, ?_⟩
  · have hall (x : ℤ) (hx : x ∈ code a d i) : x ∈ X ∧ c x = i := by
      rw [code, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hs (mem_seqAP.mpr ⟨i, by omega, rfl⟩), h₁⟩
      · exact ⟨hs (mem_seqAP.mpr ⟨i + 1, by omega, rfl⟩), h₂⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun _ hx => (hall _ hx).1, ?_⟩,
      fun x hx y hy => (hall x hx).2.trans (hall y hy).2.symm⟩
    simp [code, (term_lt a hd i).ne]
  · dsimp only [read]
    rw [decode_code hd h₁]

/-- Cut off the first k elements without assuming an interval ambient set. -/
theorem ordered_prefix (X : Block) (k : ℕ) (hk : k ≤ X.card) :
    ∃ U : Block, U ⊆ X ∧ U.card = k ∧
      ∀ x ∈ U, ∀ y ∈ X, y ∉ U → x < y := by
  induction k generalizing X with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    have hX : X.Nonempty := card_pos.mp (by omega)
    have ha := lo_mem hX
    obtain ⟨U, hu, hcard, ho⟩ := ih (X.erase (lo X)) (by
      rw [card_erase_of_mem ha]
      omega)
    have hn : lo X ∉ U := fun h => (mem_erase.mp (hu h)).1 rfl
    refine ⟨insert (lo X) U, insert_subset ha (hu.trans (erase_subset ..)),
      by rw [card_insert_of_notMem hn, hcard], ?_⟩
    intro x hx y hy hyu
    have hne : y ≠ lo X := fun h => hyu (mem_insert.mpr (.inl h))
    rcases mem_insert.mp hx with rfl | hx
    · exact lt_of_le_of_ne (lo_le hy) hne.symm
    · exact ho x hx y (mem_erase.mpr ⟨hne, hy⟩) (fun h => hyu (mem_insert.mpr (.inr h)))

def prepend (U : Block) (c : ℤ → ℕ) (x : ℤ) : ℕ :=
  if x ∈ U then 0 else c x + 1

theorem slots_prepend (X U : Block) (c : ℤ → ℕ) :
    (slots X (prepend U c)).card ≤ U.card.choose 2 + (slots (X \ U) c).card := by
  have hsub : slots X (prepend U c) ⊆ U.powersetCard 2 ∪ slots (X \ U) c := by
    intro P hP
    obtain ⟨hp, hc⟩ := mem_filter.mp hP
    obtain ⟨hs, hn⟩ := mem_powersetCard.mp hp
    by_cases hu : P ⊆ U
    · exact mem_union.mpr (.inl (mem_powersetCard.mpr ⟨hu, hn⟩))
    have hdis (x : ℤ) (hx : x ∈ P) : x ∉ U := by
      intro hxU
      apply hu
      intro y hy
      by_contra hyU
      have he := hc x hx y hy
      simp [prepend, hxU, hyU] at he
    apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun x hx => mem_sdiff.mpr ⟨hs hx, hdis x hx⟩, hn⟩, ?_⟩
    intro x hx y hy
    simpa [prepend, hdis x hx, hdis y hy] using hc x hx y hy
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  rwa [card_powersetCard] at hh

/-- Build b blocks of size s+1 and j-b of size s in increasing order.
The induction permits empty blocks, including the empty tail j=0. -/
theorem balanced (X : Block) {j s b : ℕ} (hm : X.card = j * s + b) (hb : b ≤ j) :
    ∃ c : ℤ → ℕ, Ordered X j c ∧ (slots X c).card ≤ j * s.choose 2 + b * s := by
  induction j generalizing X b with
  | zero =>
    have hzero : X = ∅ := card_eq_zero.mp (by rw [hm, zero_mul]; omega)
    subst X
    refine ⟨fun _ => 0, ⟨by simp, by simp⟩, ?_⟩
    have hno : slots ∅ (fun _ => 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hsub, hn⟩ := mem_powersetCard.mp (mem_filter.mp hP).1
      have := card_le_card hsub
      rw [card_empty] at this
      omega
    rw [hno, card_empty]
    exact Nat.zero_le _
  | succ j ih =>
    let r := min 1 b
    have hr : r ≤ b := min_le_right _ _
    have hk : s + r ≤ X.card := by rw [hm, Nat.succ_mul]; omega
    obtain ⟨U, hU, hn, ho⟩ := ordered_prefix X (s + r) hk
    have ht : (X \ U).card = j * s + (b - r) := by
      rw [card_sdiff_of_subset hU, hm, hn, Nat.succ_mul]
      omega
    obtain ⟨c, hc, hcost⟩ := ih (X \ U) ht (by dsimp [r]; omega)
    refine ⟨prepend U c, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      by_cases hu : x ∈ U
      · simp [prepend, hu]
      · have h := hc.bound x (mem_sdiff.mpr ⟨hx, hu⟩)
        simpa [prepend, hu] using h
    · intro x hx y hy hxy
      by_cases hu : x ∈ U
      · simp [prepend, hu]
      have hv : y ∉ U := fun h => (not_lt_of_ge hxy.le) (ho y h x hx hu)
      have h := hc.mono x (mem_sdiff.mpr ⟨hx, hu⟩) y (mem_sdiff.mpr ⟨hy, hv⟩) hxy
      simpa [prepend, hu, hv] using h
    · apply (slots_prepend X U c).trans
      apply (Nat.add_le_add_left hcost _).trans
      rw [hn, Nat.succ_mul]
      have hsplit : b * s = (b - r) * s + r * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr]
      have hstep : (s + r).choose 2 = s.choose 2 + r * s := by
        have hr' : r ≤ 1 := min_le_left _ _
        rcases (show r = 0 ∨ r = 1 by omega) with h | h
        · simp [h]
        · rw [h, Nat.choose_succ_succ]
          simp [add_comm]
      omega

/-- The first inequality of lg:denominator for a finite set of integers. -/
theorem progression_bound (X : Block) (j : ℕ) (hj : 0 < j) :
    (progressions X j).card ≤
      j * (X.card / j).choose 2 + X.card % j * (X.card / j) := by
  obtain ⟨c, hc, hcount⟩ := balanced X (Nat.div_add_mod X.card j).symm
    (Nat.mod_lt X.card hj).le
  exact (card_le_slots hc).trans hcount

/-- At or above the maximum AP length in X there are no APs with j gaps. -/
theorem vanish {X P : Block} {j : ℕ} (hP : Longest X P) (hj : P.card ≤ j) :
    (progressions X j).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hm, ha⟩ := mem_filter.mp hS
  obtain ⟨hs, hn⟩ := mem_powersetCard.mp hm
  have := hP.longest hs ha
  omega

theorem start_eq (a : ℤ) (d j : ℕ) : lo (seqAP a d (j + 1)) = a := by
  have h : a ∈ seqAP a d (j + 1) := mem_seqAP.mpr ⟨0, by omega, by simp⟩
  apply le_antisymm (lo_le h)
  obtain ⟨i, _, he⟩ := mem_seqAP.mp (lo_mem ⟨_, h⟩)
  rw [← he, ← Nat.cast_mul]
  omega

theorem board_starts {m d j : ℕ} {a : ℤ} :
    seqAP a d (j + 1) ⊆ board m ↔ a ∈ board (m - d * j) := by
  rw [mem_board, Nat.mul_comm d j]
  constructor
  · intro hs
    have h₀ : a ∈ seqAP a d (j + 1) := mem_seqAP.mpr ⟨0, by omega, by simp⟩
    have h₁ : a + (j : ℤ) * d ∈ seqAP a d (j + 1) :=
      mem_seqAP.mpr ⟨j, by omega, rfl⟩
    have hl := (mem_board.mp (hs h₀)).1
    have hu := (mem_board.mp (hs h₁)).2
    rw [← Nat.cast_mul] at hu
    omega
  · rintro ⟨hl, hu⟩ x hx
    obtain ⟨i, hi, rfl⟩ := mem_seqAP.mp hx
    have hmul := Nat.mul_le_mul_right d (show i ≤ j by omega)
    rw [mem_board, ← Nat.cast_mul]
    omega

/-- Counting actual board APs by step gives the sum in GapCount.positive_step_sum. -/
theorem board_count (m j : ℕ) (hj : 0 < j) :
    (progressions (board m) j).card = ∑ d ∈ Icc 1 (m / j), (m - d * j) := by
  let B (d : ℕ) := (board (m - d * j)).image fun a => seqAP a d (j + 1)
  have hstep (d : ℕ) (hd : d ∈ Icc 1 (m / j)) (S : Block) (hs : S ∈ B d) :
      step S = d := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hs
    have hp : 0 < d := (mem_Icc.mp hd).1
    apply (seqAP_line a hp (Nat.succ_pos j)).step_eq
    rw [seqAP_card a hp]
    omega
  have he : progressions (board m) j = (Icc 1 (m / j)).biUnion B := by
    ext S
    constructor
    · intro hS
      obtain ⟨hp, ha⟩ := mem_filter.mp hS
      obtain ⟨hs, hn⟩ := mem_powersetCard.mp hp
      obtain ⟨a, d, n, hd, _, rfl⟩ := (ap_iff S).mp ha
      rw [seqAP_card a hd] at hn
      subst n
      have hm := board_starts.mp hs
      have hle : d * j ≤ m := by
        have := mem_board.mp hm
        omega
      exact mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd, (Nat.le_div_iff_mul_le hj).mpr hle⟩,
        mem_image.mpr ⟨a, hm, rfl⟩⟩
    · intro hS
      obtain ⟨d, hd, hs⟩ := mem_biUnion.mp hS
      obtain ⟨a, hm, rfl⟩ := mem_image.mp hs
      have hp : 0 < d := (mem_Icc.mp hd).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨board_starts.mpr hm, seqAP_card a hp⟩,
        (seqAP_line a hp (Nat.succ_pos j)).ap⟩
  rw [he, card_biUnion]
  · apply sum_congr rfl
    intro d _
    dsimp only [B]
    rw [card_image_of_injective, card_board]
    intro a b hab
    exact (start_eq a d j).symm.trans ((congrArg lo hab).trans (start_eq b d j))
  · intro d hd e he' hne
    apply disjoint_left.mpr
    intro S hs ht
    exact hne ((hstep d hd S hs).symm.trans (hstep e he' S ht))

end
end Conjectures.Erdos272.Middle.GapBlocks
