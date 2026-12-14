module

public import Conjectures.Erdos272.DescentArmLayers

/-! Both partner discounts with primitive exterior marks. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint
open Descent (split_mass)
variable {n t Q E k : ℕ} {x c u : ℤ} {F G : Family} {X Y B W : Block}

theorem Discount.two_hits (hd : Discount n t Q E)
    (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hw : W ⊆ board n) (hX : X ⊆ W)
    (he : ∀ S ∈ G, ∃ y ∈ X, y ∈ S)
    (hy : ∀ x ∈ X, ∃ Y : Block, x ∉ Y ∧ Y.card ≤ k ∧ ∀ S ∈ G, x ∈ S → ∃ y ∈ Y, y ∈ S)
    (hXk : X.card ≤ k) (hk : 2*k ≤ W.card+1) :
    massSum G t + k^3 ≤ k*(k*(W.card+1+Q)+E) := by
  have hu := hd.double hf hb hs hw hX he hy (by omega)
  have hi : k*(2*k+X.card) ≤ 2*(k*(W.card+1+Q)+E) := by
    have hq : 2*k+X.card ≤ 2*(W.card+1+Q) := by omega
    linarith only [Nat.mul_le_mul_left k hq,Nat.zero_le E]
  have h₁ := Nat.mul_le_mul_left (k-X.card) hi
  have h₂ := Nat.sub_add_cancel hXk
  linarith only [hu,h₁,congrArg (fun a => a*(k*(W.card+1+Q)+E)) h₂,
    congrArg (fun a => a*k*(2*k+X.card)) h₂]

theorem Discount.rest (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n) :
    massSum G t + k^3 ≤ k*(k*(n+Q)+E) := by
  have hcB (S : Block) (hs : S ∈ F) (hl : S.card ≤ Y.card) : c ∈ S := by
    by_contra hn
    exact hh.not_ge ((h.lower S (mem_avoids.mpr ⟨hs,hn⟩)).trans hl)
  have meet (T : Block) (ht : T ∈ F) (S : Block) (hs : S ∈ G) :
      ∃ y ∈ T.erase c, y ∈ S := by
    obtain ⟨y,hy,hy'⟩ := h.good.hits ht (hg hs) (h.good.ne h.many ht)
    exact ⟨y,mem_erase.mpr ⟨by rintro rfl; exact hp S hs hy',hy⟩,hy'⟩
  have hY := (mem_avoids.mp r.misses).1
  have hs (S : Block) (hs : S ∈ G) : S ⊆ (board n).erase c :=
    fun _ hz => mem_erase.mpr ⟨fun he => hp S hs (he ▸ hz),h.inside (hg hs) hz⟩
  have hW : ((board n).erase c).card+1=n := by
    rw [card_erase_add_one h.point,card_board]
  have hi := hd.two_hits (h.good.sub hg) (h.inside.sub hg) hs (erase_subset ..)
    (erase_subset_erase c (h.inside hY)) (meet Y hY) (k:=k) (by
      intro x hx
      obtain ⟨T,ht,hn,hl⟩ := r.rest x (mem_erase.mp hx).1
      refine ⟨T.erase c,fun he => hn (mem_erase.mp he).2,?_,fun S hS _ => meet T ht S hS⟩
      rw [card_erase_of_mem (hcB T ht hl)]
      omega) (by rw [card_erase_of_mem (hcB Y hY le_rfl)]; exact hy) (by omega)
  rwa [hW] at hi

theorem Discount.all (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (hn : 2*Y.card ≤ n) :
    massSum G t + (Y.card^2+1)*Y.card ≤ (Y.card^2+1)*(n+1+Q)+Y.card*E := by
  have hY := (mem_avoids.mp r.misses).1
  have hw (S : Block) (hs : S ∈ G) := h.inside (hg hs)
  rcases eq_or_lt_of_le hk with he|he
  · have hm (S : Block) (hs : S ∈ G) := h.good.hits hY (hg hs) (h.good.ne h.many hY)
    have hi := hd.two_hits (h.good.sub hg) (h.inside.sub hg) hw Subset.rfl (h.inside hY) hm
      (k:=Y.card) (by
        intro x _
        obtain ⟨T,ht,hn,ht'⟩ := h.others x
        exact ⟨T,hn,by omega,fun S hS _ => h.good.hits ht (hg hS) (h.good.ne h.many ht)⟩)
      le_rfl (by rw [card_board]; omega)
    rw [card_board] at hi
    linarith only [hi,hn,Nat.zero_le n,Nat.zero_le Q]
  have hr := hd.rest h r ((avoids_sub G c).trans hg)
    (fun _ hs => (mem_avoids.mp hs).2) he le_rfl (by omega)
  have ht := through_sub G c
  have hc := hd.hit (h.good.sub (ht.trans hg)) (h.inside.sub (ht.trans hg))
    (fun S hS => hw S (ht hS)) Subset.rfl (star_through G c) h.point
    (mem_avoids.mp h.misses).2 (fun _ hS => h.good.hits (mem_avoids.mp h.misses).1
      (hg (ht hS)) (h.good.ne h.many (mem_avoids.mp h.misses).1))
    hl (by rw [card_board]; exact hn)
  rw [card_board] at hc
  rw [split_mass G c]
  have hy : Y.card-1+1=Y.card := by omega
  rw [← hy] at hc ⊢
  linarith only [hc,hr,Nat.zero_le (Y.card-1)]

end PairRay.DescentArm
end
end Conjectures.Erdos272
