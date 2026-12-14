module

public import Conjectures.Erdos272.Private

/-! Counting by sorted pairs and by distinct private certificates. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


section Counting

variable {α β : Type} {A : Finset α} {B : Finset β}

theorem count_cert (R : α → β → Prop)
    (hex : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (hu : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, R a b → R a' b → a = a') :
    A.card ≤ B.card := by
  classical
  choose f hf h using hex
  rw [← card_attach (s := A)]
  apply card_le_card_of_injOn (fun a : ↥A => f a.val a.property)
  · exact fun a _ => hf _ a.property
  intro a _ a' _ he
  dsimp at he
  apply Subtype.ext
  exact hu _ a.property _ a'.property _ (hf _ a.property) (h _ a.property)
    (he.symm ▸ h _ a'.property)

theorem count_inj (f : α → β) (hm : ∀ a ∈ A, f a ∈ B)
    (hi : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a') : A.card ≤ B.card :=
  card_le_card_of_injOn f (fun a ha => hm a ha) (fun a ha b hb => hi a ha b hb)

theorem count_cover [DecidableEq α] (f : β → Finset α)
    (h : ∀ a ∈ A, ∃ b ∈ B, a ∈ f b) :
    A.card ≤ ∑ b ∈ B, (f b).card := by
  have sub : A ⊆ B.biUnion f := fun a ha => mem_biUnion.mpr (h a ha)
  exact (card_le_card sub).trans card_biUnion_le

theorem count_cover_le [DecidableEq α] (f : β → Finset α)
    (h : ∀ a ∈ A, ∃ b ∈ B, a ∈ f b) (k : ℕ) (hb : ∀ b ∈ B, (f b).card ≤ k) :
    A.card ≤ B.card * k := by
  have sub : A ⊆ B.biUnion f := fun a ha => mem_biUnion.mpr (h a ha)
  exact (card_le_card sub).trans (card_biUnion_le_card_mul B f k hb)

theorem count_disjoint [DecidableEq β] (f : α → Finset β)
    (sub : ∀ a ∈ A, f a ⊆ B)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ f a, b ∈ f a' → a = a') :
    ∑ a ∈ A, (f a).card ≤ B.card := by
  have dis : (↑A : Set α).PairwiseDisjoint f := by
    intro a ha b hb hab
    exact disjoint_left.mpr fun _ x y => hab (h a ha b hb _ x y)
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr sub)

theorem count_pack [DecidableEq β] (f : α → Finset β)
    (sub : ∀ a ∈ A, f a ⊆ B)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ f a, b ∈ f a' → a = a')
    (k : ℕ) (hk : ∀ a ∈ A, k ≤ (f a).card) : A.card * k ≤ B.card := by
  simpa using (sum_le_sum hk).trans (count_disjoint f sub h)

theorem count_union [DecidableEq α] {B C : Finset α}
    (h : ∀ a ∈ A, a ∈ B ∨ a ∈ C) : A.card ≤ B.card + C.card :=
  (card_le_card (show A ⊆ B ∪ C from fun a ha => mem_union.mpr (h a ha))).trans
    (card_union_le B C)

end Counting

abbrev Pair := ℤ × ℤ
abbrev Pool := Finset Pair
def pairs (S : Block) : Pool := S.offDiag.filter fun p => p.1 < p.2
def tie (x y : ℤ) : Pair := (min x y, max x y)
def links (c : ℤ) (S : Block) := pairs (S.erase c)
def covered (F : Family) (c : ℤ) := F.biUnion (links c)

variable {S T : Block} {c x y : ℤ} {p : Pair} {F G : Family}

@[simp] theorem mem_pairs : p ∈ pairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  rw [pairs, mem_filter, mem_offDiag]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.ne⟩,h.2.2⟩⟩

theorem tie_mem (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : tie x y ∈ pairs S := by
  rcases lt_or_gt_of_ne ne with k|k
  · simp [tie,min_eq_left k.le,max_eq_right k.le,hx,hy,k]
  · simp [tie,min_eq_right k.le,max_eq_left k.le,hx,hy,k]

theorem pairs_mono (h : S ⊆ T) : pairs S ⊆ pairs T := by
  intro p hp
  obtain ⟨x,y,l⟩ := mem_pairs.mp hp
  exact mem_pairs.mpr ⟨h x,h y,l⟩

theorem pairs_card (S : Block) : 2 * (pairs S).card + S.card = S.card * S.card := by
  let neg := S.offDiag.filter fun p => ¬ p.1 < p.2
  have he : (pairs S).card = neg.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨x,y,k⟩ := mem_pairs.mp hp
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨y,x,k.ne'⟩,not_lt.mpr k.le⟩
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      obtain ⟨x,y,k⟩ := mem_offDiag.mp h1
      exact mem_pairs.mpr ⟨y,x,lt_of_le_of_ne (not_lt.mp h2) k.symm⟩
    · intros; rfl
    · intros; rfl
  have h : (pairs S).card + neg.card = S.offDiag.card :=
    card_filter_add_card_filter_not _
  rw [offDiag_card] at h
  have k : S.card ≤ S.card * S.card := Nat.le_mul_self _
  omega

theorem card_pairs (S : Block) : (pairs S).card = S.card.choose 2 := by
  have h := pairs_card S
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
  omega

theorem links_card (h : c ∈ S) : (links c S).card = (S.card - 1).choose 2 := by
  rw [links,card_pairs,card_erase_of_mem h]

theorem mem_links : p ∈ links c S ↔
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ c ∧ p.2 ≠ c ∧ p.1 < p.2 := by
  simp only [links,mem_pairs,mem_erase]
  tauto

theorem links_mono (c : ℤ) (h : S ⊆ T) : links c S ⊆ links c T :=
  pairs_mono (erase_subset_erase c h)

theorem mem_covered : p ∈ covered F c ↔ ∃ S ∈ F, p ∈ links c S := mem_biUnion

theorem covered_mono (c : ℤ) (h : F ⊆ G) : covered F c ⊆ covered G c := by
  intro p hp
  obtain ⟨S,hs,hl⟩ := mem_covered.mp hp
  exact mem_covered.mpr ⟨S,h hs,hl⟩

theorem covered_sub {n : ℕ} (c : ℤ) (h : Inside n F) :
    covered F c ⊆ links c (board n) := by
  intro p hp
  obtain ⟨S,hs,hl⟩ := mem_covered.mp hp
  exact links_mono c (h hs) hl

theorem count_crooked (hf : Good F) {U : Pool} (g : G ⊆ F) (hc : Star G c)
    (supply : ∀ S ∈ G, ∃ p ∈ U, p ∈ links c S ∧ ¬ Spans S c p.1 p.2) :
    G.card ≤ U.card := by
  apply count_cert _ supply
  intro S hs T ht p _ h1 h2
  obtain ⟨x,y,_⟩ := mem_links.mp h1.1
  obtain ⟨u,v,_⟩ := mem_links.mp h2.1
  exact hf.unique (g hs) (g ht) (hc hs) x y (hc ht) u v h1.2

end
end Conjectures.Erdos272
