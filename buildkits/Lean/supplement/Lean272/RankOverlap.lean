module

public import Lean272.WitnessSplit

/-! Proper splits in the incidence branch of ledger6.tex.
When h > k and the minimum row size is k, the absence of a proper
split on overlaps of size 2 through k-2 forces the extreme intersection
pattern. Near classes, rather than necessarily their individual rows,
are disjoint away from c. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.RankOverlap
open Finset WorstPoint WitnessSplit
open scoped Classical

variable {n k : ℕ} {F R : Family} {c u : ℤ} {B Y S T U I : Block}

/-- A proper split is witnessed by a row of the same size, not merely by
a row of the ambient family. -/
def SplitByLevel (F : Family) (k : ℕ) (I : Block) : Prop :=
  ∃ U ∈ level F k, 0 < (I ∩ U).card ∧ (I ∩ U).card < I.card

/-- The incidence hypothesis allows a split at size k-1. -/
def Unsplit (F : Family) (k : ℕ) : Prop :=
  ∀ S ∈ level F k, ∀ T ∈ level F k, S ≠ T →
    2 ≤ (S ∩ T).card → (S ∩ T).card ≤ k - 2 →
      ¬ SplitByLevel F k (S ∩ T)

/-- Any set containing c and another point admits a proper split. -/
theorem split_at_center (w : Witness F n c B) (r : Second F c u Y)
    (gap : Y.card < B.card) (floor : NoShort F Y.card)
    (hc : c ∈ I) (hi : 2 ≤ I.card) : SplitByLevel F Y.card I := by
  obtain ⟨x, hx, hxc⟩ := exists_mem_ne hi c
  obtain ⟨U, hu, hxu, size⟩ := r.rest x hxc
  have hU : U ∈ level F Y.card := mem_level.mpr ⟨hu, le_antisymm size (floor U hu)⟩
  refine ⟨U, hU, card_pos.mpr ⟨c, mem_inter.mpr ⟨hc, level_through w gap hU⟩⟩, ?_⟩
  have sub : I ∩ U ⊆ I.erase x := by
    intro z hz
    obtain ⟨hzi, hzu⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => hxu (e ▸ hzu), hzi⟩
  have hle := card_le_card sub
  rw [card_erase_of_mem hx] at hle
  omega

/-- In particular the intermediate overlap in the first alternative
admits a proper splitting witness at the second minimum. -/
theorem split_overlap (w : Witness F n c B) (r : Second F c u Y)
    (gap : Y.card < B.card) (floor : NoShort F Y.card)
    (hs : S ∈ level F Y.card) (ht : T ∈ level F Y.card)
    (lo : 2 ≤ (S ∩ T).card) : SplitByLevel F Y.card (S ∩ T) :=
  split_at_center w r gap floor
    (mem_inter.mpr ⟨level_through w gap hs, level_through w gap ht⟩) lo

/-- With a strict gap the incidence predicate rules out every intermediate
overlap. This implication does not require a ban on split (k-1)-sets. -/
theorem extreme_of_unsplit (w : Witness F n c B) (r : Second F c u Y)
    (gap : Y.card < B.card) (floor : NoShort F Y.card)
    (inc : Unsplit F Y.card) : NoSplit F Y.card := by
  apply no_split w.good
  rintro ⟨S, hs, T, ht, ne, lo, hi⟩
  exact inc S hs T ht ne lo hi (split_overlap w r gap floor hs ht lo)

/-- The classes used by the incidence argument. -/
def Near (k : ℕ) (S T : Block) : Prop :=
  S = T ∨ (S ∩ T).card = k - 1

theorem Near.symm (h : Near k S T) : Near k T S := by
  rcases h with he | he
  · exact Or.inl he.symm
  · exact Or.inr (by rw [inter_comm, he])

/-- At most one representative per class. -/
def Separated (R : Family) (k : ℕ) : Prop :=
  ∀ S ∈ R, ∀ T ∈ R, S ≠ T → ¬ Near k S T

/-- A transversal exists. Symmetry alone suffices for this selection. -/
theorem select_representatives (F : Family) (k : ℕ) :
    ∃ R ⊆ F, Separated R k ∧ ∀ S ∈ F, ∃ T ∈ R, Near k S T := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_, ?_⟩
    · intro S hs
      exact (notMem_empty S hs).elim
    · intro S hs
      exact (notMem_empty S hs).elim
  | @insert X F _ ih =>
    obtain ⟨R, sub, sep, cover⟩ := ih
    by_cases h : ∃ T ∈ R, Near k X T
    · refine ⟨R, sub.trans (subset_insert X F), sep, ?_⟩
      intro S hs
      rcases mem_insert.mp hs with rfl | hs
      · exact h
      · exact cover S hs
    refine ⟨insert X R, insert_subset (mem_insert_self ..)
      (sub.trans (subset_insert X F)), ?_, ?_⟩
    · intro S hs T ht ne hst
      rcases mem_insert.mp hs with hsX | hsR
      · subst S
        exact h ⟨T, (mem_insert.mp ht).resolve_left ne.symm, hst⟩
      rcases mem_insert.mp ht with htX | htR
      · subst T
        exact h ⟨S, hsR, hst.symm⟩
      exact sep S hsR T htR ne hst
    · intro S hs
      rcases mem_insert.mp hs with hsx | hs
      · subst S
        exact ⟨X, mem_insert_self .., Or.inl rfl⟩
      obtain ⟨T, ht, hst⟩ := cover S hs
      exact ⟨T, mem_insert.mpr (Or.inr ht), hst⟩

/-- A shared point away from the center forces two rows into one class. -/
theorem near_of_meet (w : Witness F n c B) (gap : k < B.card)
    (extreme : NoSplit F k) (hs : S ∈ level F k) (ht : T ∈ level F k)
    {x : ℤ} (hxs : x ∈ S.erase c) (hxt : x ∈ T.erase c) : Near k S T := by
  by_cases eq : S = T
  · exact Or.inl eq
  right
  apply (extreme S hs T ht eq).resolve_left
  intro h1
  exact (mem_erase.mp hxs).1 (card_le_one.mp h1.le x
    (mem_inter.mpr ⟨(mem_erase.mp hxs).2, (mem_erase.mp hxt).2⟩)
    c (mem_inter.mpr ⟨level_through w gap hs, level_through w gap ht⟩))

/-- The entire union of off-center tails in the class of S. -/
noncomputable def support (F : Family) (k : ℕ) (c : ℤ) (S : Block) : Block :=
  ((level F k).filter (Near k S)).biUnion (fun T => T.erase c)

/-- Even the unions of the tails of distinct classes are disjoint. -/
theorem class_matching (w : Witness F n c B) (gap : k < B.card)
    (hk : 4 ≤ k) (extreme : NoSplit F k) (sub : R ⊆ level F k)
    (sep : Separated R k) :
    Set.PairwiseDisjoint (R : Set Block) (support F k c) := by
  intro S hs T ht ne
  apply disjoint_left.mpr
  intro x hxs hxt
  unfold support at hxs hxt
  obtain ⟨P, hp, hxp⟩ := mem_biUnion.mp hxs
  obtain ⟨Q, hq, hxq⟩ := mem_biUnion.mp hxt
  obtain ⟨hp', hsp⟩ := mem_filter.mp hp
  obtain ⟨hq', htq⟩ := mem_filter.mp hq
  have hpq := near_of_meet w gap extreme hp' hq' hxp hxq
  have hsq := near_trans hk extreme (sub hs) hp' hq' hsp hpq
  exact sep S hs T ht ne (near_trans hk extreme (sub hs) hq' (sub ht) hsq htq.symm)

/-- Rank-to-matching transfer at a strict gap, including an actual choice
of representatives covering every row at the second minimum. -/
theorem rank_matching (w : Witness F n c B) (r : Second F c u Y)
    (gap : Y.card < B.card) (hk : 4 ≤ Y.card) (floor : NoShort F Y.card)
    (inc : Unsplit F Y.card) :
    ∃ R ⊆ level F Y.card, Separated R Y.card ∧
      (∀ S ∈ level F Y.card, ∃ T ∈ R, Near Y.card S T) ∧
      Set.PairwiseDisjoint (R : Set Block) (fun S => S.erase c) ∧
      Set.PairwiseDisjoint (R : Set Block) (support F Y.card c) := by
  have extreme := extreme_of_unsplit w r gap floor inc
  obtain ⟨R, sub, sep, cover⟩ := select_representatives (level F Y.card) Y.card
  refine ⟨R, sub, sep, cover, ?_, class_matching w gap hk extreme sub sep⟩
  intro S hs T ht ne
  apply disjoint_left.mpr
  intro x hxs hxt
  exact sep S hs T ht ne (near_of_meet w gap extreme (sub hs) (sub ht) hxs hxt)

end Conjectures.Erdos272.Middle.RankOverlap
