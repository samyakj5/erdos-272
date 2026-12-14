module

public import Conjectures.Erdos272.Ratios

/-! Reserving pairs simultaneously for one or two avoiders and for all rooted progressions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B C : Block} {t : ℕ} {p : Pair}
open scoped Classical

def miss (n : ℕ) (c : ℤ) (B : Block) : Block := board n \ insert c B
def ban (n : ℕ) (c : ℤ) (B : Block) := pairs (miss n c B)
def involved (n : ℕ) (U : Block) : Pool := (U ×ˢ board n) ∪ (board n ×ˢ U)
def rootedAP (F : Family) (c : ℤ) := through (regular F) c
def used (F : Family) (c : ℤ) := covered (rootedAP F c) c

@[simp] theorem mem_miss : x ∈ miss n c B ↔ x ∈ board n ∧ x ≠ c ∧ x ∉ B := by
  simp [miss]

theorem ban_sub (n : ℕ) (c : ℤ) (B : Block) : ban n c B ⊆ links c (board n) :=
  pairs_mono (fun _ h => mem_erase.mpr ⟨(mem_miss.mp h).2.1,(mem_miss.mp h).1⟩)

theorem ban_inter (n : ℕ) (c : ℤ) (B C : Block) :
    ban n c B ∩ ban n c C = pairs (miss n c B ∩ miss n c C) := by
  ext p
  simp only [ban,mem_inter,mem_pairs]; tauto

theorem involved_bound (n : ℕ) (U : Block) : (involved n U).card ≤ 2*n*U.card := by
  apply (card_union_le ..).trans
  rw [card_product,card_product,card_board]
  exact le_of_eq (by ring)

theorem rooted_eq (F : Family) (c : ℤ) : rootedAP F c = regular (through F c) := by
  ext
  simp only [rootedAP,mem_regular,mem_through]
  tauto

theorem rooted_sub (F : Family) (c : ℤ) : rootedAP F c ⊆ F :=
  (through_sub ..).trans (regular_sub ..)

theorem no_use (hf : Good F) (hs : S ∈ F) (hc : c ∈ S) (ha : ¬ AP S)
    (hl : p ∈ links c S) (hn : ¬ Spans S c p.1 p.2) : p ∉ used F c := by
  intro hu
  obtain ⟨T,ht,hp⟩ := mem_covered.mp hu
  obtain ⟨hT,hc'⟩ := mem_through.mp ht
  obtain ⟨hT,hT',_⟩ := mem_regular.mp hT
  have h1 := mem_links.mp hl
  have h2 := mem_links.mp hp
  have he := hf.unique hs hT hc h1.1 h1.2.1 hc' h2.1 h2.2.1 hn
  exact ha (he.symm ▸ hT')

theorem sort_private (hc : c ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : x ≠ c) (h2 : y ≠ c) (h : ¬ Spans S c x y) :
    tie x y ∈ links c S ∧ ¬ Spans S c (tie x y).1 (tie x y).2 := by
  have hn : x ≠ y := fun e => h (e ▸ span_repeat hc hx)
  refine ⟨tie_mem (mem_erase.mpr ⟨h1,hx⟩) (mem_erase.mpr ⟨h2,hy⟩) hn,?_⟩
  rcases le_total x y with l|l
  · simpa only [tie,min_eq_left l,max_eq_right l] using h
  simpa only [tie,min_eq_right l,max_eq_left l] using (show ¬ Spans S c y x from fun g => h g.flip)

theorem tie_free (h : x ∈ B ∨ y ∈ B) : tie x y ∉ ban n c B := by
  intro hh
  obtain ⟨h1,h2,_⟩ := mem_pairs.mp hh
  have k1 := (mem_miss.mp h1).2.2
  have k2 := (mem_miss.mp h2).2.2
  rcases le_total x y with l|l
  · simp only [tie,min_eq_left l,max_eq_right l] at k1 k2
    exact h.elim k1 k2
  simp only [tie,min_eq_right l,max_eq_left l] at k1 k2
  exact h.elim k2 k1

theorem tie_involved (hx : x ∈ board n) (hy : y ∈ U) : tie x y ∈ involved n U := by
  rcases le_total x y with l|l
  · simp only [tie,min_eq_left l,max_eq_right l]
    exact mem_union_right _ (mem_product.mpr ⟨hx,hy⟩)
  simp only [tie,min_eq_right l,max_eq_left l]
  exact mem_union_left _ (mem_product.mpr ⟨hy,hx⟩)

theorem reserve_partner (h : TransitiveAt S c) (ha : ¬AP S) (hc : c ∈ S)
    (hs : S ⊆ board n) (hb : c ∉ B) (hd : c ∉ C)
    (h1 : ∃ x ∈ S, x ∈ B) (h2 : ∃ y ∈ S, y ∈ C)
    (hu : B ≠ C → miss n c B ∩ miss n c C ⊆ U) :
    ∃ p ∈ links c S, ¬ Spans S c p.1 p.2 ∧
      (p ∉ ban n c B ∪ ban n c C ∨ p ∈ involved n U) := by
  obtain ⟨x,hx,hxb⟩ := h1
  obtain ⟨y,hy,hyc⟩ := h2
  have hx' : x ≠ c := fun he => hb (he ▸ hxb)
  have hy' : y ≠ c := fun he => hd (he ▸ hyc)
  by_cases hxy : Spans S c x y
  · obtain ⟨z,hz,hz',hn⟩ := h.partner hc ha hx'
    have hn' : ¬ Spans S c y z := fun h' => hn (h hx' hz' hy' hxy h')
    have k := sort_private hc hx hz hx' hz' hn
    by_cases hzC : z ∈ C
    · exact ⟨_,k.1,k.2,.inl (fun he => (mem_union.mp he).elim
        (tie_free (.inl hxb)) (tie_free (.inr hzC)))⟩
    by_cases hzB : z ∈ B
    · have k' := sort_private hc hy hz hy' hz' hn'
      exact ⟨_,k'.1,k'.2,.inl (fun he => (mem_union.mp he).elim
        (tie_free (.inr hzB)) (tie_free (.inl hyc)))⟩
    by_cases he : B = C
    · subst C
      exact ⟨_,k.1,k.2,.inl (by rw [union_idempotent]; exact tie_free (.inl hxb))⟩
    have hzU := hu he (mem_inter.mpr ⟨mem_miss.mpr ⟨hs hz,hz',hzB⟩,
      mem_miss.mpr ⟨hs hz,hz',hzC⟩⟩)
    exact ⟨_,k.1,k.2,.inr (tie_involved (hs hx) hzU)⟩
  have k := sort_private hc hx hy hx' hy' hxy
  exact ⟨_,k.1,k.2,.inl (fun he => (mem_union.mp he).elim
    (tie_free (.inl hxb)) (tie_free (.inr hyc)))⟩

end
end Conjectures.Erdos272
