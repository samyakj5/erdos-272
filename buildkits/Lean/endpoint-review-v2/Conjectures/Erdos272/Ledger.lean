module

public import Conjectures.Erdos272.Reserve

/-! The two reserve inequalities, with explicit accumulated errors. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B C : Block} {t : ℕ} {p : Pair}
open scoped Classical

def losses (F : Family) (n t : ℕ) := 5*(n*t^81)+(heavy F t).card

theorem Rooted.reserve (h : Rooted F n t c) (hb : B ∈ avoids F c) (hd : C ∈ avoids F c)
    (hu : B ≠ C → miss n c B ∩ miss n c C ⊆ U) :
    (ban n c B ∪ ban n c C ∪ used F c).card ≤
      (regular F).card + losses F n t + 2*n*U.card := by
  let A := crooked (smalls F t)
  let D := ban n c B ∪ ban n c C
  let K := D ∪ used F c
  let V := links c (board n)
  let W := V \ K
  let Q := lowRatios n c (t^80)
  have hsub : A ⊆ F := (filter_subset ..).trans (smalls_sub F t)
  have hstar : Star A c := h.star.sub (filter_subset ..)
  have hsmall : A.card ≤ (W ∪ Q ∪ involved n U).card := by
    apply count_crooked h.good hsub hstar
    intro S hs
    have hs' := hsub hs
    have hc := hstar hs
    have ha := (mem_crooked.mp hs).2
    have ht := h.inside hs'
    by_cases hh : TransitiveAt S c
    · obtain ⟨hb',hn⟩ := mem_avoids.mp hb
      obtain ⟨hd',hk⟩ := mem_avoids.mp hd
      obtain ⟨p,hp,hp',hp''⟩ := reserve_partner hh ha hc ht hn hk
        (h.good.hits hs' hb' ⟨c,hc⟩) (h.good.hits hs' hd' ⟨c,hc⟩) hu
      refine ⟨p,?_,hp,hp'⟩
      rcases hp'' with hv|hv
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨links_mono c ht hp,
          fun hu' => (mem_union.mp hu').elim hv (no_use h.good hs' hc ha hp hp')⟩))
      exact mem_union_right _ hv
    obtain ⟨p,hp,hp',hp''⟩ := nontransitive (mem_smalls.mp (mem_crooked.mp hs).1).2 hh
    exact ⟨p,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨links_mono c ht hp,hp'⟩)),
      hp,hp''⟩
  have hk : K ⊆ V := union_subset (union_subset (ban_sub ..) (ban_sub ..))
    (covered_sub c (h.inside.sub (rooted_sub ..)))
  have hl : W.card+K.card = V.card := card_sdiff_add_card_eq_card hk
  have ht : n + V.card = base n := base_decomp h.mem
  have hq : Q.card ≤ 3*(n*t^81) := ratio_count h.size h.mem
  have h1 := card_union_le (W ∪ Q) (involved n U)
  have h2 := card_union_le W Q
  have h3 := involved_bound n U
  have h4 := h.enough
  have h5 := h.toLargeFamily.breakdown
  have h6 := h.size.linear
  change K.card ≤ _
  change F.card ≤ _ + A.card at h5
  unfold losses
  omega

theorem Rooted.one (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    (ban n c B).card + (used F c \ ban n c B).card ≤ (regular F).card + losses F n t := by
  have he := h.reserve hb hb (U := ∅) (fun hn => (hn rfl).elim)
  rw [union_idempotent,card_empty,mul_zero,add_zero,union_comm,← card_sdiff_add_card] at he
  rwa [add_comm]

theorem Rooted.both (h : Rooted F n t c) (hb : B ∈ avoids F c) (hd : C ∈ avoids F c) :
    (ban n c B).card+(ban n c C).card ≤
      (regular F).card + losses F n t + 3*n*(miss n c B ∩ miss n c C).card := by
  let U := miss n c B ∩ miss n c C
  have he := h.reserve hb hd (U := U) (fun _ => Subset.rfl)
  have h1 : (ban n c B ∪ ban n c C).card ≤ _ := (card_le_card subset_union_left).trans he
  have h2 := card_union_add_card_inter (ban n c B) (ban n c C)
  rw [ban_inter] at h2
  have h3 : (pairs U).card ≤ n*U.card := by
    have hs : U ⊆ board n := fun _ hx => (mem_miss.mp (mem_inter.mp hx).1).1
    have hh : pairs U ⊆ board n ×ˢ U := fun _ hp =>
      mem_product.mpr ⟨hs (mem_pairs.mp hp).1,(mem_pairs.mp hp).2.1⟩
    simpa only [card_product,card_board] using card_le_card hh
  rw [← h2]
  exact (Nat.add_le_add h1 h3).trans (le_of_eq (by dsimp [U]; ring))

theorem Rooted.used_le (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    (used F c).card ≤ (regular F).card + losses F n t := by
  have hv := card_le_card_sdiff_add_card (s := used F c) (t := ban n c B)
  have := h.one hb
  omega

theorem miss_card (hc : c ∈ board n) (hs : S ⊆ board n) (hn : c ∉ S) :
    (miss n c S).card + (S.card+1) = n := by
  have he := card_sdiff_add_card_eq_card (insert_subset hc hs)
  rw [card_insert_of_notMem hn,card_board] at he
  exact he

theorem LargeFamily.loss_limit (h : LargeFamily F n t) :
    10^40*(losses F n t+1000*n*t) ≤ 1006*n^2 := by
  have h1 := h.heavy_small
  have h2 := h.size.nt_bound
  have h3 := Nat.mul_le_mul_left (10^40) h.size.linear.1
  unfold losses
  rw [mul_assoc 1000,mul_add,mul_add, mul_left_comm (10^40) 5, mul_left_comm (10^40) 1000]
  omega

end
end Conjectures.Erdos272
