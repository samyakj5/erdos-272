module

public import Conjectures.Erdos272.RiverSupport

/-! Two complementary estimates for the family of sets below the second threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
open PairRay.Hit ShortBound
variable {n k t N i Q m : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}

private theorem portLine (hk : 9 ≤ k) (ha : ∀ S ∈ G, AP S)
    (hb : ∀ S ∈ G, S.card < k) (hc : ∀ S ∈ G, ∀ T ∈ G, k ≤ (S ∩ T).card+3) :
    G.card ≤ 6 := by
  by_cases hg : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hg]
  obtain ⟨R,hR,hh⟩ := exists_max_image G lo hg
  let U (S : Block) := S.filter (fun x => x < lo R)
  let A := ((range 3) ×ˢ (range 3)).filter (fun p => p.2 ≤ p.1)
  have hA : A.card = 6 := by decide +kernel
  have key (S) (hs : S ∈ G) : (U S).card + k ≤ S.card+3 := by
    have hw : U S ⊆ S \ R := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_sdiff.mpr ⟨hz,fun hy => hz'.not_ge (lo_le hy)⟩
    have h₁ := card_le_card hw
    have h₂ := hc S hs R hR
    have h₃ := card_inter_add_card_sdiff S R
    omega
  have align (S) (hs : S ∈ G) (T) (ht : T ∈ G) :
      step T ∣ step S ∧ (S ∩ T).Nonempty := by
    have ha₁ := hb S hs
    have ha₂ := hb T ht
    have ha₃ := hc S hs T ht
    have ha₄ := card_union_add_card_inter S T
    have ha₅ := card_sdiff_add_card_eq_card (show T ⊆ S ∪ T from subset_union_right)
    exact common_step (ha S hs).line (ha T ht).line
      (S:=S ∪ T) subset_union_left subset_union_right (by omega)
  have order (S) (hs : S ∈ G) (T) (ht : T ∈ G) (he : (U S).card = (U T).card) :
      lo T ≤ lo S := by
    by_contra! hl
    have hd := Nat.dvd_antisymm (align T ht S hs).1 (align S hs T ht).1
    have hS := (ha S hs).line
    have hT := (ha T ht).line
    obtain ⟨x,hx⟩ := (align S hs T ht).2
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    have hm : lo R ≤ hi S := by
      obtain ⟨y,hy⟩ := (align S hs R hR).2
      exact (lo_le (mem_inter.mp hy).2).trans (le_hi (mem_inter.mp hy).1)
    have hu : U T ⊂ U S := by
      apply (ssubset_iff_of_subset _).mpr
      · refine ⟨lo S,mem_filter.mpr ⟨lo_mem hS.ne,hl.trans_le (hh _ ht)⟩,?_⟩
        exact fun h => hl.not_ge (lo_le (mem_filter.mp h).1)
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(hS.mem_iff hx).mpr ⟨hl.le.trans (lo_le hz),hz'.le.trans hm,
        by rw [hd];exact hT.divides hx' hz⟩,hz'⟩
    exact (card_lt_card hu).ne he.symm
  rw [← hA]
  apply count_inj (fun S => (S.card+3-k,(U S).card))
  · intro S hs
    have := key S hs
    have := hb S hs
    simp only [A,mem_filter,mem_product,mem_range]
    omega
  intro S hs T ht he
  have hu := congrArg Prod.snd he
  have hv := congrArg Prod.fst he
  change S.card+3-k=T.card+3-k at hv
  have hl := le_antisymm (order _ ht _ hs (Eq.symm hu)) (order _ hs _ ht hu)
  have hd := Nat.dvd_antisymm (align T ht S hs).1 (align S hs T ht).1
  have hT : Line T (step S) := hd.symm ▸ (ha T ht).line
  have hh : S.card=T.card := by have := key _ hs; have := key _ ht; omega
  apply (ha S hs).line.ext hT hl
  have hw := (ha S hs).line.width
  rw [hl,hh] at hw
  have := hT.width
  omega

theorem portCount (w : Witness F n c B) (r : Second F c u Y) (hB : Y.card ≤ B.card)
    (hk : 9 ≤ Y.card) (hz : ¬FarPair F Y.card) : (lower F Y.card).card ≤ n+4 := by
  let W := lower F Y.card
  let G := W.filter AP
  let L := W.filter (fun S => ¬AP S)
  have h₁ : G.card ≤ 6 := by
    apply portLine hk (fun _ hs => (mem_filter.mp hs).2)
      (fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2)
    intro S hs T ht
    by_contra! ha
    exact hz ⟨S,(mem_filter.mp hs).1,T,(mem_filter.mp ht).1,by omega⟩
  have he : G.card+L.card = W.card := card_filter_add_card_filter_not _
  have hn : Y.card ≤ n := (card_le_card (w.inside (mem_avoids.mp r.misses).1)).trans_eq (card_board n)
  have h₂ : L.card+2 ≤ n := by
    by_cases hl : L.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hl,card_empty];omega
    have sub : L ⊆ F := (filter_subset ..).trans (filter_subset ..)
    refine PairRay.fixed_pair (w.good.sub sub) (w.inside.sub sub) ?_ ?_
      r.diff (fun _ hs => (mem_filter.mp hs).2) hl
    · intro S hs
      have ha := (mem_filter.mp (mem_filter.mp hs).1).2
      by_contra hf
      exact ha.not_ge (hB.trans (w.lower _ (mem_avoids.mpr ⟨sub hs,hf⟩)))
    intro S hs
    have ha := (mem_filter.mp (mem_filter.mp hs).1).2
    by_contra hf
    exact ha.not_ge (r.lower _ (mem_avoids.mpr ⟨sub hs,hf⟩))
  change W.card ≤ _
  omega

end WorstPoint.Dawn
end
end Conjectures.Erdos272

