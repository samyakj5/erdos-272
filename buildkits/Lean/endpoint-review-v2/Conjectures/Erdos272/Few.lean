module

public import Conjectures.Erdos272.OneAvoider

/-! A gap for all families with at most two exceptions to a common point. Each exception costs a missing coordinate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B : Block}
open scoped Classical

theorem credits_vs_one (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hB : B ∈ avoids F c) :
    (credits F c n).card + 1 ≤ (board n \ B).card := by
  let G := insert B (through F c)
  have hsub : G ⊆ F := insert_subset (avoids_sub _ _ hB) (through_sub F c)
  have hB' : B ∈ avoids G c := mem_avoids.mpr ⟨mem_insert_self ..,(mem_avoids.mp hB).2⟩
  have s : credits F c n ⊆ credits G c n := by
    intro d hd
    obtain ⟨k,⟨S,hs,hw⟩,hm⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨k,⟨_,mem_insert_of_mem (mem_through.mpr ⟨hs,hw.2.2.1⟩),hw⟩,
      mem_insert_of_mem (mem_through.mpr ⟨hm,by simp [Minus]⟩)⟩
  have t : holes G c n ⊆ board n \ B := by
    intro x hx
    obtain ⟨hx,ha⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hx,fun hh => ha (mem_available.mpr ⟨hx,?_⟩)⟩
    intro T ht
    obtain ⟨ht,hn⟩ := mem_avoids.mp ht
    rcases mem_insert.mp ht with rfl|h
    · exact hh
    · exact (hn (star_through F c h)).elim
  have := credits_deduct (hf.sub hsub) (hb.sub hsub) hc hB'
  exact (Nat.add_le_add_right (card_le_card s) 1).trans (this.trans (card_le_card t))

theorem credits_vs_two (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : 2 ≤ (avoids F c).card) :
    (credits F c n).card + 2 ≤ (holes F c n).card := by
  by_contra! hn
  have eq (B : Block) (hB : B ∈ avoids F c) : B = available F c n := by
    have he := credits_vs_one hf hb hc hB
    have hk := card_sdiff_add_card_eq_card (hb (avoids_sub _ _ hB))
    rw [card_board] at hk
    have ht := holes_card F c n
    symm
    exact eq_of_subset_of_card_le (fun _ hx => (mem_available.mp hx).2 B hB) (by omega)
  have h1 : (avoids F c).card ≤ 1 := card_le_one.mpr fun S hs T ht =>
    (eq S hs).trans (eq T ht).symm
  omega

theorem exception_count (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : 2 ≤ (avoids F c).card) :
    F.card + 2 ≤ n.choose 2 + 1 + (avoids F c).card := by
  have m := credits_vs_two hf hb hc h
  have t := rooted_pay hf hb (through_sub F c) (star_through F c)
  have u := split_through F c
  have v := holes_card F c n
  have w := base_decomp hc
  unfold base at w
  omega

theorem few_avoiders (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : 1 ≤ (avoids F c).card) (k : (avoids F c).card ≤ 2) :
    F.card ≤ n.choose 2 + 1 := by
  rcases eq_or_lt_of_le h with e|e
  · exact one_avoider_bound hf hb hc e.symm
  have := exception_count hf hb hc e
  omega

theorem gap_many (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (h : szabo n < F.card) :
    (n-1)/4 + 3 ≤ (avoids F c).card := by
  by_cases hv : (avoids F c).Nonempty
  · have hv' := card_pos.mpr hv
    unfold szabo base at h
    by_cases k : (avoids F c).card ≤ 2
    · have := few_avoiders hf hb hc hv' k
      omega
    have := exception_count hf hb hc (by omega)
    omega
  · have hs : Star F c := fun S hS => by
      by_contra hn
      exact hv ⟨S,mem_avoids.mpr ⟨hS,hn⟩⟩
    exact (h.not_ge (sharp_star_bound hf hb hs)).elim

/-- Any admissible family of 83 sets on [13] misses each point at least six times. -/
theorem thirteen_six (hf : Good F) (hb : Inside 13 F) (h : 83 ≤ F.card)
    (hc : c ∈ board 13) :
    6 ≤ (avoids F c).card := by
  exact gap_many hf hb hc ((by decide : szabo 13 < 83).trans_le h)

end
end Conjectures.Erdos272
