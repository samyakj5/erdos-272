module

public import Conjectures.Erdos272.BarFrame

/-! Retain the short sets underlying the wide case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Bar
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

open WorstPoint.Gram (extract exactSize)

theorem divide (w : Witness F n c B) (z : Second F c x Y) (hk : 4 ≤ Y.card)
    (hn : 2*Y.card ≤ n) : (WorstPoint.Gram.Wide F n Y.card ∧ Short F Y.card 1) ∨ WorstPoint.Gram.Sparse F n Y.card := by
  by_cases h : ∀ S ∈ F, Y.card ≤ S.card
  case neg =>
    push Not at h
    obtain ⟨S,hs,hl⟩ := h
    have hu : x ∈ S := by
      by_contra hx
      exact hl.not_ge (z.lower S (mem_avoids.mpr ⟨hs,hx⟩))
    have hs' : S ∩ Y ⊂ S :=
      (ssubset_iff_of_subset inter_subset_left).mpr ⟨x,hu,
        fun hi => (mem_avoids.mp z.misses).2 (mem_inter.mp hi).2⟩
    exact .inl ⟨extract w hs (mem_avoids.mp z.misses).1 rfl hn
      (by have := card_lt_card hs'; omega) (.inl hl),.inl ⟨S,hs,by omega⟩⟩
  let G := exactSize F Y.card
  have he : G ⊆ F := filter_subset ..
  by_cases hw : ∃ S ∈ G, ∃ T ∈ G, 2 ≤ (S ∩ T).card ∧ (S ∩ T).card+2 ≤ Y.card
  · obtain ⟨S,hs,T,ht,h₁,h₂⟩ := hw
    exact .inl ⟨extract w (he hs) (he ht) (mem_filter.mp ht).2 hn h₂
      (.inr ⟨(mem_filter.mp hs).2,h₁⟩),
      .inr ⟨S,he hs,T,he ht,by have := (mem_filter.mp hs).2;omega,
        by have := (mem_filter.mp ht).2;omega,by omega,by omega⟩⟩
  right
  refine ⟨h,Conjectures.Erdos272.Gram.Tight.rank (G:=G) (k:=Y.card)
    ⟨hk,fun _ hs => (mem_filter.mp hs).2,?_⟩ (w.inside.sub he)⟩
  intro S hs T ht hne
  have h₁ : 1 ≤ (S ∩ T).card := by
    obtain ⟨x,hx,hx'⟩ := w.good.hits (he hs) (he ht) (w.good.ne w.many (he hs))
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  have h₂ : (S ∩ T).card < Y.card := by
    by_contra! h₀
    have hS : S = S ∩ T := eq_of_subset_of_card_le inter_subset_left
      ((mem_filter.mp hs).2.le.trans h₀) |>.symm
    have hT : T = S ∩ T := eq_of_subset_of_card_le inter_subset_right
      ((mem_filter.mp ht).2.le.trans h₀) |>.symm
    exact hne (hS.trans hT.symm)
  have h₃ : ¬ (2 ≤ (S ∩ T).card ∧ (S ∩ T).card+2 ≤ Y.card) :=
    fun hv => hw ⟨S,hs,T,ht,hv⟩
  omega



theorem dense (w : Witness F n c B) (hk : 4 ≤ k) (hh : k < (WorstPoint.Dawn.lower F k).card) : Short F k 2 := by
  obtain ⟨S,hS,T,hT,hne⟩ := one_lt_card.mp ((by omega : 1 ≤ k).trans_lt hh)
  obtain ⟨hS,hs⟩ := mem_filter.mp hS
  obtain ⟨hT,ht⟩ := mem_filter.mp hT
  by_cases hs' : S.card ≤ k-2
  · exact .inl ⟨S,hS,hs'⟩
  by_cases ht' : T.card ≤ k-2
  · exact .inl ⟨T,hT,ht'⟩
  obtain ⟨x,hx,hx'⟩ := w.good.hits hS hT (w.good.ne w.many hS)
  have hi : 1 ≤ (S ∩ T).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  refine .inr ⟨S,hS,T,hT,by omega,by omega,?_,by omega⟩
  by_contra! hno
  have hr : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hu : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (hr.symm.trans hu)

end ShortBound.Bar

end
end Conjectures.Erdos272
