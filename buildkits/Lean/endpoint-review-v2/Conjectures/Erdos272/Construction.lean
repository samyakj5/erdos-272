module

public import Conjectures.Erdos272.Few

/-! The basic star of singletons, pairs and triples. A sharp construction without a common point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {p q : Pair}

def pointPair (c x : ℤ) : Block := {c,x}
def triple (c : ℤ) (p : Pair) : Block := {c,p.1,p.2}
def shortFamily (n : ℕ) (c : ℤ) : Family :=
  (board n).image (pointPair c) ∪ (links c (board n)).image (triple c)

theorem pointPair_inj (c : ℤ) : Function.Injective (pointPair c) := by
  intro x y he
  have hx : x ∈ pointPair c y := he ▸ (by simp [pointPair] : x ∈ pointPair c x)
  have hy : y ∈ pointPair c x := he.symm ▸ (by simp [pointPair] : y ∈ pointPair c y)
  simp [pointPair] at hx hy
  omega

theorem triple_card (hp : p ∈ links c S) : (triple c p).card = 3 := by
  obtain ⟨-, -,hn,hm,hxy⟩ := mem_links.mp hp
  rw [triple,card_insert_of_notMem (by simp [hn.symm,hm.symm]),card_pair hxy.ne]

theorem triple_inj (c : ℤ) (S : Block) : Set.InjOn (triple c) ↑(links c S) := by
  intro p hp q hq he
  obtain ⟨-, -,hn,hm,hxy⟩ := mem_links.mp hp
  obtain ⟨-, -,hu,hv,huv⟩ := mem_links.mp hq
  have h1 : p.1 ∈ triple c q := he ▸ (by simp [triple] : p.1 ∈ triple c p)
  have h2 : p.2 ∈ triple c q := he ▸ (by simp [triple] : p.2 ∈ triple c p)
  simp [triple] at h1 h2
  apply Prod.ext <;> omega

theorem short_card (hc : c ∈ board n) : (shortFamily n c).card = base n := by
  rw [shortFamily,card_union_of_disjoint,card_image_of_injective _ (pointPair_inj _),
    card_image_iff.mpr (triple_inj c (board n)),card_board,base_decomp hc]
  apply disjoint_left.mpr
  intro S hx hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨x,_,he⟩ := mem_image.mp hx
  have h : (pointPair c x).card ≤ 2 := card_le_two
  rw [he,triple_card hp] at h
  omega

theorem short_props (hc : c ∈ board n) (hS : S ∈ shortFamily n c) :
    S ⊆ board n ∧ c ∈ S ∧ S.card ≤ 3 := by
  rcases mem_union.mp hS with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨insert_subset hc (singleton_subset_iff.mpr hx),mem_insert_self ..,
      card_le_two.trans (by decide)⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have h := mem_links.mp hp
    exact ⟨insert_subset hc (insert_subset h.1 (singleton_subset_iff.mpr h.2.1)),
      mem_insert_self ..,(triple_card hp).le⟩

theorem short_good (hc : c ∈ board n) : Good (shortFamily n c) := by
  intro S hS T hT hne
  obtain ⟨_,hs,ls⟩ := short_props hc hS
  obtain ⟨_,ht,lt⟩ := short_props hc hT
  apply small_ap ⟨c,mem_inter.mpr ⟨hs,ht⟩⟩
  by_contra! h
  have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := S) (s₂ := T)) (by omega)
  have hf := eq_of_subset_of_card_le (inter_subset_right (s₁ := S) (s₂ := T)) (by omega)
  exact hne (he.symm.trans hf)

/-- Delete the singleton and add the complement of the centre. -/
def antiStar (n : ℕ) (c : ℤ) : Family :=
  insert ((board n).erase c) ((shortFamily n c).erase {c})

theorem antiStar_card (hc : c ∈ board n) : (antiStar n c).card = base n := by
  have hm : {c} ∈ shortFamily n c :=
    mem_union_left _ (mem_image.mpr ⟨c,hc,by simp [pointPair]⟩)
  have hn : (board n).erase c ∉ (shortFamily n c).erase {c} := by
    intro h
    exact notMem_erase _ _ (short_props hc (mem_erase.mp h).2).2.1
  rw [antiStar,card_insert_of_notMem hn,card_erase_of_mem hm,short_card hc,base]
  omega

theorem antiStar_inside (hc : c ∈ board n) : Inside n (antiStar n c) := by
  intro S hs
  rcases mem_insert.mp hs with rfl|h
  · exact erase_subset ..
  exact (short_props hc (mem_erase.mp h).2).1

theorem antiStar_inter (hc : c ∈ board n) (h : S ∈ (shortFamily n c).erase {c}) :
    AP (S ∩ (board n).erase c) := by
  obtain ⟨hn,hm⟩ := mem_erase.mp h
  obtain ⟨hs,cs,ls⟩ := short_props hc hm
  have he : S ∩ (board n).erase c = S.erase c := by
    ext x
    simp only [mem_inter,mem_erase]
    exact ⟨fun ht => ⟨ht.2.1,ht.1⟩,fun ht => ⟨ht.2,ht.1,hs ht.2⟩⟩
  rw [he]
  refine small_ap ?_ (by rw [card_erase_of_mem cs]; omega)
  by_contra h0
  have h1 := insert_erase cs
  rw [not_nonempty_iff_eq_empty.mp h0] at h1
  exact hn h1.symm

theorem antiStar_good (hc : c ∈ board n) : Good (antiStar n c) := by
  intro S hS T hT hn
  rcases mem_insert.mp hS with rfl | h
  · rcases mem_insert.mp hT with rfl | ht
    · exact (hn rfl).elim
    · rw [inter_comm]
      exact antiStar_inter hc ht
  · rcases mem_insert.mp hT with rfl | ht
    · exact antiStar_inter hc h
    exact short_good hc (mem_erase.mp h).2 (mem_erase.mp ht).2 hn

theorem antiStar_no_center (hc : c ∈ board n) (hn : 3 ≤ n) (x : ℤ) :
    ¬ Star (antiStar n c) x := by
  intro hs
  have h : x ∈ (board n).erase c := hs (mem_insert_self ..)
  have hk : 1 < ((board n).erase c).card := by rw [card_erase_of_mem hc,card_board]; omega
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne hk x
  obtain ⟨hyc,hy⟩ := mem_erase.mp hy
  have hm : pointPair c y ∈ shortFamily n c :=
    mem_union_left _ (mem_image.mpr ⟨y,hy,rfl⟩)
  have he : pointPair c y ≠ {c} := by
    intro he
    have : y ∈ pointPair c y := by simp [pointPair]
    rw [he,mem_singleton] at this
    contradiction
  have hxy := hs (mem_insert_of_mem (mem_erase.mpr ⟨he,hm⟩))
  simp only [pointPair,mem_insert,mem_singleton] at hxy
  exact hxy.elim (mem_erase.mp h).1 hyx.symm

end
end Conjectures.Erdos272
