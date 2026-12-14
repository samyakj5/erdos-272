module

public import Conjectures.Erdos272.DescentArmPrices

/-! A two-block hitting partition for the ordinary case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint

variable {n k b j r : ℕ} {x c u : ℤ} {F G : Family} {X Y B I W : Block}

def Hits (I S : Block) : Prop := ∃ x ∈ I, x ∈ S

def Gate (F : Family) (X : Block) (r : ℕ) : Prop :=
  ∀ x ∈ X, ∃ Z : Block, x ∉ Z ∧ Z.card ≤ r ∧ ∀ S ∈ F, x ∈ S → Hits Z S

structure Twins (n k b : ℕ) (F : Family) (I X : Block) (r : ℕ) : Prop where
  left : I ⊆ board n
  right : X ⊆ board n \ I
  lp : 1 ≤ I.card
  short : I.card = 1 ∨ 1 ≤ X.card
  add : I.card + X.card = k
  low : k ≤ r
  high : I.card*r+k ≤ I.card*k+b
  limit : I.card+r ≤ n+1
  cover : ∀ S ∈ F, ¬Hits I S → Hits X S
  common : Gate F I r
  rest : Gate (F.filter (fun S => ¬Hits I S)) X X.card

theorem hit_diff {S : Block} (hm : Hits Y S) (hn : ¬Hits I S) : Hits (Y \ I) S := by
  obtain ⟨x,hx,hx'⟩ := hm
  exact ⟨x,mem_sdiff.mpr ⟨hx,fun hi => hn ⟨x,hi,hx'⟩⟩,hx'⟩

theorem gate_sub (h : Gate F X r) (hg : G ⊆ F) : Gate G X r := by
  intro x hx
  obtain ⟨Z,h₁,h₂,h₃⟩ := h x hx
  exact ⟨Z,h₁,h₂,fun _ hs => h₃ _ (hg hs)⟩

theorem twin_blocks (h : Witness F n c B) (z : Second F c u Y)
    (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hn : 2*Y.card ≤ n) :
    ∃ I X r, Twins n Y.card B.card F I X r := by
  have hY := (mem_avoids.mp z.misses).1
  have hit {T : Block} (ht : T ∈ F) {S : Block} (hs : S ∈ F) : Hits T S :=
    h.good.hits ht hs (h.good.ne h.many ht)
  have common (I : Block) : Gate F I B.card := by
    intro x _
    obtain ⟨Z,hz,hx,hl⟩ := h.others x
    exact ⟨Z,hx,hl,fun _ hs _ => hit hz hs⟩
  rcases eq_or_lt_of_le hk with he|he
  · obtain ⟨x,hx⟩ := h.good.ne h.many hY
    obtain ⟨T,ht,hx',ht'⟩ := h.others x
    let I := Y ∩ T
    have hi : I ⊆ Y := inter_subset_left
    obtain ⟨y,hy,hy'⟩ := hit hY ht
    have hp : 1 ≤ I.card := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hy'⟩⟩
    have hr : I.card ≤ Y.card := card_le_card hi
    have ha := card_sdiff_add_card_eq_card hi
    refine ⟨I,Y \ I,B.card,hi.trans (h.inside hY),
      sdiff_subset_sdiff (h.inside hY) Subset.rfl,hp,
      .inr (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun hI => hx' (mem_inter.mp hI).2⟩⟩),by omega,hk,by rw [he],
      by omega,fun _ hs => hit_diff (hit hY hs),common I,?_⟩
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hT := card_sdiff_add_card_eq_card (show I ⊆ T from inter_subset_right)
    refine ⟨T \ I,?_,by omega,fun _ hs _ =>
      hit_diff (hit ht (mem_filter.mp hs).1) (mem_filter.mp hs).2⟩
    exact fun hT => hv' (mem_inter.mpr ⟨hv,(mem_sdiff.mp hT).1⟩)
  have forced (T : Block) (ht : T ∈ F) (hl : T.card ≤ Y.card) : c ∈ T := by
    by_contra hx
    have := h.lower T (mem_avoids.mpr ⟨ht,hx⟩)
    omega
  let I : Block := {c}
  have hx : I ⊆ Y := singleton_subset_iff.mpr (forced Y hY le_rfl)
  have hi : I.card = 1 := card_singleton _
  have ha := card_sdiff_add_card_eq_card hx
  refine ⟨I,Y \ I,B.card,hx.trans (h.inside hY),sdiff_subset_sdiff (h.inside hY) Subset.rfl,
    by omega,.inl hi,by omega,hk,by rw [hi,one_mul,one_mul,add_comm],by omega,fun _ hs => hit_diff (hit hY hs),
    common I,?_⟩
  intro v hv
  have hv' : v ≠ c := fun hv' => (mem_sdiff.mp hv).2 (mem_singleton.mpr hv')
  obtain ⟨T,ht,hn',ht'⟩ := z.rest v hv'
  have hT := card_sdiff_add_card_eq_card (show I ⊆ T from singleton_subset_iff.mpr (forced T ht ht'))
  exact ⟨T \ I,fun hi => hn' (mem_sdiff.mp hi).1,by omega,fun _ hs _ =>
    hit_diff (hit ht (mem_filter.mp hs).1) (mem_filter.mp hs).2⟩

end PairRay.DescentArm
end
end Conjectures.Erdos272
