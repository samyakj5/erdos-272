module

public import Conjectures.Erdos272.ReduceSecond

/-! Witness selection and the three cases of Lemma lg:witness.
Here Y.card is the second minimum avoider size k. The relation on the
last two cases is the one used to form the Gram matrix blocks. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.WitnessSplit
open Finset WorstPoint
open scoped Classical

variable {n k : ℕ} {F : Family} {c u : ℤ} {B Y S T U : Block}

/-- Members at the exact threshold, without a crookedness restriction. -/
def level (F : Family) (k : ℕ) : Family := F.filter (fun E => E.card = k)

@[simp] theorem mem_level : S ∈ level F k ↔ S ∈ F ∧ S.card = k := mem_filter

def NoShort (F : Family) (k : ℕ) : Prop := ∀ E ∈ F, k ≤ E.card

def Intermediate (F : Family) (k : ℕ) : Prop :=
  ∃ E ∈ level F k, ∃ D ∈ level F k, E ≠ D ∧
    2 ≤ (E ∩ D).card ∧ (E ∩ D).card ≤ k - 2

def First (F : Family) (k : ℕ) : Prop :=
  (∃ E ∈ F, E.card < k) ∨ Intermediate F k

def Single (F : Family) (k : ℕ) : Prop :=
  NoShort F k ∧ ∀ E ∈ level F k, ∀ D ∈ level F k, E ≠ D → (E ∩ D).card = 1

def NoSplit (F : Family) (k : ℕ) : Prop :=
  ∀ E ∈ level F k, ∀ D ∈ level F k, E ≠ D →
    (E ∩ D).card = 1 ∨ (E ∩ D).card = k - 1

def Clustered (F : Family) (k : ℕ) : Prop :=
  NoShort F k ∧ NoSplit F k ∧
    ∃ E ∈ level F k, ∃ D ∈ level F k, E ≠ D ∧ (E ∩ D).card = k - 1

/-- The ordering of the two minima follows even for an abstract Second. -/
theorem second_le (w : Witness F n c B) (r : Second F c u Y) : Y.card ≤ B.card := by
  obtain ⟨E, hE, hu, he⟩ := w.others u
  exact (r.lower E (mem_avoids.mpr ⟨hE, hu⟩)).trans he

theorem short_points (w : Witness F n c B) (r : Second F c u Y)
    (hs : S ∈ F) (h : S.card < Y.card) : c ∈ S ∧ u ∈ S := by
  constructor
  · by_contra hc
    exact h.not_ge ((second_le w r).trans (w.lower S (mem_avoids.mpr ⟨hs, hc⟩)))
  · by_contra hu
    exact h.not_ge (r.lower S (mem_avoids.mpr ⟨hs, hu⟩))

/-- This bound still applies when one of the two short rows contains the other. -/
theorem short_overlap (w : Witness F n c B) (r : Second F c u Y)
    (hs : S ∈ F) (hs' : S.card < Y.card) (ht : T ∈ F) (ht' : T.card < Y.card) :
    2 ≤ (S ∩ T).card := by
  obtain ⟨sc, su⟩ := short_points w r hs hs'
  obtain ⟨tc, tu⟩ := short_points w r ht ht'
  have sub : ({c, u} : Block) ⊆ S ∩ T :=
    insert_subset (mem_inter.mpr ⟨sc, tc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨su, tu⟩))
  simpa [r.diff] using card_le_card sub

/-- If the largest minimum exceeds k all k-rows pass through its point. -/
theorem level_through (w : Witness F n c B) (hk : k < B.card)
    (hs : S ∈ level F k) : c ∈ S := by
  obtain ⟨hS, he⟩ := mem_level.mp hs
  by_contra hc
  exact hk.not_ge ((w.lower S (mem_avoids.mpr ⟨hS, hc⟩)).trans he.le)

/-- Choose a point off c in an arbitrary row and a shortest avoider of it.
The intersection is nonempty and proper in the original row. -/
theorem partner (w : Witness F n c B) (r : Second F c u Y) (hs : S ∈ F) :
    ∃ x ∈ S, x ≠ c ∧ ∃ T ∈ F, x ∉ T ∧
      (∀ D ∈ avoids F x, T.card ≤ D.card) ∧ T.card ≤ Y.card ∧
      S ≠ T ∧ 1 ≤ (S ∩ T).card ∧ (S ∩ T).card < S.card := by
  obtain ⟨hb, hc⟩ := mem_avoids.mp w.misses
  obtain ⟨x, hx, hxb⟩ := w.good.hits hs hb (w.good.ne w.many hs)
  have hxc : x ≠ c := fun e => hc (e ▸ hxb)
  obtain ⟨D, hd, hxd, hd'⟩ := r.rest x hxc
  have hda : D ∈ avoids F x := mem_avoids.mpr ⟨hd, hxd⟩
  obtain ⟨T, ht, hmin⟩ := exists_min_image (avoids F x) card ⟨D, hda⟩
  obtain ⟨hT, hxt⟩ := mem_avoids.mp ht
  have hne : S ≠ T := fun e => hxt (e ▸ hx)
  refine ⟨x, hx, hxc, T, hT, hxt, hmin, (hmin D hda).trans hd',
    hne, card_pos.mpr (w.good hs hT hne).ne, ?_⟩
  have sub : S ∩ T ⊆ S.erase x := by
    intro y hy
    obtain ⟨hys, hyt⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => hxt (e ▸ hyt), hys⟩
  have hle := card_le_card sub
  rw [card_erase_of_mem hx] at hle
  have hpos := card_pos.mpr (w.good.ne w.many hs)
  omega


/-- Under the last two alternatives Y itself has a distinct k-row partner. -/
theorem second_pair (w : Witness F n c B) (r : Second F c u Y)
    (floor : NoShort F Y.card) :
    Y ∈ level F Y.card ∧ ∃ T ∈ level F Y.card,
      Y ≠ T ∧ 1 ≤ (Y ∩ T).card ∧ (Y ∩ T).card < Y.card := by
  have hy := (mem_avoids.mp r.misses).1
  obtain ⟨_, _, _, T, ht, _, _, ht', hne, lo, hi⟩ := partner w r hy
  exact ⟨mem_level.mpr ⟨hy, rfl⟩, T,
    mem_level.mpr ⟨ht, le_antisymm ht' (floor T ht)⟩, hne, lo, hi⟩

theorem level_overlap (good : Good F) (hs : S ∈ level F k) (ht : T ∈ level F k)
    (hne : S ≠ T) : 1 ≤ (S ∩ T).card ∧ (S ∩ T).card < k := by
  obtain ⟨hS, hs'⟩ := mem_level.mp hs
  obtain ⟨hT, ht'⟩ := mem_level.mp ht
  refine ⟨card_pos.mpr (good hS hT hne).ne, ?_⟩
  by_contra! hge
  have he : S ∩ T = S :=
    eq_of_subset_of_card_le inter_subset_left (hs'.le.trans hge)
  have sub : S ⊆ T := by
    rw [← he]
    exact inter_subset_right
  exact hne (eq_of_subset_of_card_le sub (ht'.le.trans hs'.ge))

/-- Absence of an intermediate overlap leaves only the two extreme sizes. -/
theorem no_split (good : Good F) (h : ¬ Intermediate F k) : NoSplit F k := by
  intro S hs T ht hne
  obtain ⟨lo, hi⟩ := level_overlap good hs ht hne
  by_cases h1 : (S ∩ T).card = 1
  · exact Or.inl h1
  right
  by_contra htop
  exact h ⟨S, hs, T, ht, hne, by omega, by omega⟩

/-- The three alternatives, with existence of a pair built into the
second outcome to avoid a vacuous single-intersection hypothesis. -/
theorem alternatives (w : Witness F n c B) (r : Second F c u Y) :
    First F Y.card ∨
      (Single F Y.card ∧ ∃ T ∈ level F Y.card, Y ≠ T ∧ (Y ∩ T).card = 1) ∨
      Clustered F Y.card := by
  by_cases first : First F Y.card
  · exact Or.inl first
  have floor : NoShort F Y.card := by
    intro E he
    exact le_of_not_gt fun h => first (Or.inl ⟨E, he, h⟩)
  have extreme := no_split w.good (k := Y.card) (fun h => first (Or.inr h))
  by_cases top : ∃ E ∈ level F Y.card, ∃ D ∈ level F Y.card,
      E ≠ D ∧ (E ∩ D).card = Y.card - 1
  · exact Or.inr (Or.inr ⟨floor, extreme, top⟩)
  have single : Single F Y.card := by
    refine ⟨floor, ?_⟩
    intro S hs T ht hne
    exact (extreme S hs T ht hne).resolve_right (fun h => top ⟨S, hs, T, ht, hne, h⟩)
  obtain ⟨hy, T, ht, hne, _⟩ := second_pair w r floor
  exact Or.inr (Or.inl ⟨single, T, ht, hne, single.2 Y hy T ht hne⟩)

/-- In case one the shorter-member clause also supplies a pair of
witnesses, including the strict upper bound on the overlap. -/
theorem first_pair (w : Witness F n c B) (r : Second F c u Y) (h : First F Y.card) :
    (∃ E ∈ F, ∃ D ∈ F, E.card < Y.card ∧ D.card ≤ Y.card ∧ E ≠ D ∧
      1 ≤ (E ∩ D).card ∧ (E ∩ D).card < E.card) ∨ Intermediate F Y.card := by
  rcases h with ⟨E, he, he'⟩ | mid
  · obtain ⟨_, _, _, D, hd, _, _, hd', hne, lo, hi⟩ := partner w r he
    exact Or.inl ⟨E, he, D, hd, he', hd', hne, lo, hi⟩
  exact Or.inr mid

/-- The transitivity needed for the block structure in the Gram argument. -/
theorem near_trans (hk : 4 ≤ k) (extreme : NoSplit F k)
    (hs : S ∈ level F k) (ht : T ∈ level F k) (hu : U ∈ level F k)
    (hst : S = T ∨ (S ∩ T).card = k - 1)
    (htu : T = U ∨ (T ∩ U).card = k - 1) :
    S = U ∨ (S ∩ U).card = k - 1 := by
  rcases hst with rfl | a
  · exact htu
  rcases htu with rfl | b
  · exact Or.inr a
  by_cases he : S = U
  · exact Or.inl he
  right
  apply (extreme S hs U hu he).resolve_left
  have sub : (S ∩ T) ∪ (T ∩ U) ⊆ T := union_subset inter_subset_right inter_subset_left
  have sub' : (S ∩ T) ∩ (T ∩ U) ⊆ S ∩ U := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hl).1, (mem_inter.mp hr).2⟩
  have h1 := (card_le_card sub).trans (mem_level.mp ht).2.le
  have h2 := card_le_card sub'
  have h3 := card_union_add_card_inter (S ∩ T) (T ∩ U)
  omega

end Conjectures.Erdos272.Middle.WitnessSplit

