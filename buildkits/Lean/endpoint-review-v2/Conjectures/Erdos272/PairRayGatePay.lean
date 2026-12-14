module

public import Conjectures.Erdos272.PairRayGateSpare

/-! Paying for the progressions and trapped rows together, using at most one unit per short step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

theorem double_pay (hcut : Cut F n c a) (hf : Good F)
    (h2 : 2 ≤ (trappedAt F n c d).card) :
    (byStep (regular (through F c)) d).card + 1 ≤ (spent F n c d).card := by
  obtain ⟨⟨S,hs,h⟩,⟨T,ht,y,h',hy⟩⟩ := (trap_count hf n c d).2 h2
  have hd := h.line.pos
  let A := byStep (regular (through F c)) d
  by_cases h4 : c+4*d ∈ T
  · let i := expandPair c d (3,4)
    have hi : i ∈ spent F n c d := h'.spare ht hf hy h4
    have hn : i ∉ tokens A c d \ openings F n c := by
      intro he
      obtain ⟨W,hw,hiw⟩ := mem_covered.mp (mem_tokens.mp (mem_sdiff.mp he).1).1
      have hu : pix c d 4 ∈ W := (mem_links.mp hiw).2.1
      rw [show pix c d 4 = c+4*d by unfold pix; ring] at hu
      exact fourth_forbidden hf hs h hw hu
    have hk := card_le_card (insert_subset hi (spent_subset (regular_sub_pool F n c d)))
    rw [card_insert_of_notMem hn] at hk
    exact (Nat.add_le_add_right (regular_outside hcut hf hd) 1).trans hk
  · have ho := h'.second_opening (locked_trap ht) hy h4
    have he : ∀ W ∈ A, (cell c d W).2 = 3 :=
      fun _ hw => short_endpoint hf hs h ho hw
    let i := expandPair c d (2,3)
    have hi : i ∈ spent F n c d := h'.keep ht hf hy
    have hh : A.card ≤ ((spent F n c d).erase i).card := by
      apply count_inj (fun W => expandPair c d (column (cell c d W).1))
      · intro W hw
        exact mem_erase.mpr ⟨fun hq => column_ne _ (pair_inj c hd hq),
          column_spent hf hw (he W hw)⟩
      · intro W hw W' hw' he'
        have ha := regular_slice (star_through F c) d
        exact (ha.line hw).cell_inj (ha.line hw') (ha.star hw) (ha.star hw')
          (Prod.ext (column_inj (pair_inj c hd he')) ((he W hw).trans (he W' hw').symm))
    rw [card_erase_of_mem hi] at hh
    have := card_pos.mpr (show (spent F n c d).Nonempty from ⟨_,hi⟩)
    change A.card + 1 ≤ _
    omega

theorem step_pay (hcut : Cut F n c a) (hf : Good F) (hb : Inside n F)
    (hc : c ∈ board n) (hd : 0 < d) :
    (byStep (regular (through F c)) d).card + (trappedAt F n c d).card ≤
    (spent F n c d).card + (if d ≤ (n-1)/4 then 1 else 0) := by
  have h := (regular_outside hcut hf hd).trans (card_le_card
    (spent_subset (regular_sub_pool F n c d)))
  by_cases h1 : (trappedAt F n c d).Nonempty
  · obtain ⟨S,hs⟩ := h1
    obtain ⟨hs,y,hy⟩ := mem_filter.mp hs
    have hu := (mem_Icc.mp (locked_index hb hc hs hy)).2
    rw [ite_eq_left hu]
    have hmax := (trap_count hf n c d).1
    by_cases h2 : 2 ≤ (trappedAt F n c d).card
    · have h3 := double_pay hcut hf h2
      omega
    · omega
  · rw [not_nonempty_iff_eq_empty.mp h1,card_empty]
    omega

theorem regular_locked_pay (hcut : Cut F n c a) (hf : Good F) (hb : Inside n F)
    (hc : c ∈ board n) :
    (regular (through F c)).card + (locked F n c).card ≤
      (covered (poolRows F n c) c \ openings F n c).card + (n-1)/4 := by
  have ht : (∑ d ∈ Icc 1 n, (spent F n c d).card) ≤
      (covered (poolRows F n c) c \ openings F n c).card := by
    apply count_disjoint
    · intro d _ i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_tokens.mp hm).1,hn⟩
    · intro d _ e _ i hi hj
      exact (mem_tokens.mp (mem_sdiff.mp hi).1).2.symm.trans
        (mem_tokens.mp (mem_sdiff.mp hj).1).2
  have hsum := sum_le_sum (s := Icc 1 n)
    (fun d hd => step_pay hcut hf hb hc (mem_Icc.mp hd).1)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,Nat.cast_id] at hsum
  have hc' : ((Icc 1 n).filter fun d => d ≤ (n-1)/4).card ≤ (n-1)/4 := by
    have hsub : (Icc 1 n).filter (fun d => d ≤ (n-1)/4) ⊆ Icc 1 ((n-1)/4) := by
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,he⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  rw [steps_count (hb.sub (through_sub F c))]
  exact (Nat.add_le_add_left (locked_cover hf hb hc) _).trans
    (hsum.trans (Nat.add_le_add ht hc'))


theorem loose_pay (hf : Good F) (hb : Inside n F) (c : ℤ) :
    (crooked (through F c) \ locked F n c).card ≤
      ((links c (board n) \ openings F n c) \ (covered (poolRows F n c) c \ openings F n c)).card := by
  have hs : crooked (through F c) \ locked F n c ⊆ through F c :=
    sdiff_subset.trans (filter_subset ..)
  have hsub := through_sub F c
  have hstar := star_through F c
  apply count_crooked hf (hs.trans hsub) (hstar.sub hs)
  intro S hS
  obtain ⟨hC,hL⟩ := mem_sdiff.mp hS
  obtain ⟨hi,hn⟩ := mem_crooked.mp hC
  have hr : ¬ Trapped S c (openings F n c) := fun h => hL (mem_filter.mpr ⟨hC,h⟩)
  unfold Trapped at hr
  push Not at hr
  obtain ⟨x,hx,hxc,y,hy,hyc,hxy,hsp,hq⟩ := hr
  have hp : (x,y) ∈ links c S := mem_links.mpr ⟨hx,hy,hxc,hyc,hxy⟩
  refine ⟨(x,y),mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨links_mono _ (hb (hsub hi)) hp,hq⟩,?_⟩,hp,hsp⟩
  intro hm
  obtain ⟨T,ht,hp'⟩ := mem_covered.mp (mem_sdiff.mp hm).1
  have hu := pool_sub _ _ _ ht
  have ht' := mem_links.mp hp'
  have he := hf.unique (hsub hi) (hsub hu) (hstar hi) hx hy (hstar hu) ht'.1 ht'.2.1 hsp
  subst T
  rcases mem_union.mp ht with ht|ht
  · exact hn (mem_regular.mp ht).2.1
  exact hL ht

theorem rooted (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 2 ≤ F.card) :
    (through F c).card + (openings F n c).card ≤
      (available F c n).card + (links c (board n)).card + (n-1)/4 := by
  by_cases hs : (openings F n c).Nonempty
  · obtain ⟨a,hcut⟩ := cut_exists hf hn hs
    have h1 := tiny_count hf hb (through_sub F c) (star_through F c)
    have h2 := loose_pay hf hb c
    have h3 := regular_locked_pay hcut hf hb hc
    have h4 := card_sdiff_add_card_eq_card (openings_sub F n c)
    have h5 := card_sdiff_add_card_eq_card (sdiff_subset_sdiff
      (covered_sub c (hb.sub ((pool_sub F n c).trans (through_sub F c))))
      (Subset.rfl : openings F n c ⊆ openings F n c))
    have h6 := split_regular (through F c)
    have h7 := card_sdiff_add_card_eq_card
      (show locked F n c ⊆ crooked (through F c) from filter_subset ..)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,add_zero]
    exact (rooted_pay hf hb (through_sub F c) (star_through F c)).trans
      (Nat.add_le_add_left (credit_cap hb c) _)

end GatePay

end
end Conjectures.Erdos272
