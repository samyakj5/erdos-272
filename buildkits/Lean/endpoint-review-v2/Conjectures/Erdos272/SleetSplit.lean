module

public import Conjectures.Erdos272.SleetPivot

/-! Discard the exterior and a short interval around the anchor, then count the two remaining classes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {g : ℕ}

theorem spread (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hw : Atoll.Safe n k s d A a) (hg : ∀ z, (fans F z).card ≤ g)
    (hp : ∀ S ∈ F, ∃ z ∈ V, z ∈ fringe S) :
    F.card ≤ V.card*2 + (2*s+2*d+(exterior n A).card)*g := by
  let X := exterior n A ∪ Ioc (a-d) (a+d)
  let U := F \ touch F X
  let L := U.filter (fun S => hi (core S)<a+d)
  let R := U.filter (fun S => ¬hi (core S)<a+d)
  have hl : L ⊆ F := (filter_subset ..).trans sdiff_subset
  have hr : R ⊆ F := (filter_subset ..).trans sdiff_subset
  have hu (S) (hs : S ∈ U) (z) (hz : z ∈ fringe S) :
      z ∈ region A ∧ (z ≤ a-d ∨ a+d < z) := by
    obtain ⟨hs,hno⟩ := mem_sdiff.mp hs
    have hout : z ∉ X := fun hy => hno (mem_filter.mpr ⟨hs,z,hy,hz⟩)
    simp only [X,mem_union,mem_Ioc,not_or] at hout
    have hb := h.inside hs (mem_sdiff.mp hz).1
    exact ⟨Classical.byContradiction fun he => hout.1 (mem_sdiff.mpr ⟨hb,he⟩),by omega⟩
  have hL (S) (hs : S ∈ L) (z) (hz : z ∈ fringe S) : a+d < z := by
    obtain ⟨he,hu⟩ := hu S (mem_filter.mp hs).1 z hz
    rcases hu with hv|hv
    · have := above l h hf (hl hs) hz hw he (by omega)
      have := reach h (hl hs)
      have := (mem_filter.mp hs).2
      omega
    exact hv
  have hR (S) (hs : S ∈ R) (z) (hz : z ∈ fringe S) : z ≤ a-d := by
    obtain ⟨he,hu⟩ := hu S (mem_filter.mp hs).1 z hz
    rcases hu with hv|hv
    · exact hv
    exact ((mem_filter.mp hs).2 (below l h hf (hr hs) hz hw he (by omega))).elim
  have hR' (S) (hs : S ∈ R) : a < lo (core S)+d := by
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive (hr hs))
    exact above l h hf (hr hs) hz hw (hu S (mem_filter.mp hs).1 z hz).1
      (by have := hR S hs z hz; omega)
  have h₁ : L.card ≤ (V.filter (fun z => a<z)).card*2+s*g := by
    apply pivot (h.sub hl) (fun z => (card_le_card (filter_subset_filter _ hl)).trans (hg z))
    · intro S hs
      obtain ⟨z,hz,hz'⟩ := hp S (hl hs)
      exact ⟨z,mem_filter.mpr ⟨hz,by have := hL S hs z hz'; omega⟩,hz'⟩
    intro S hs T ht z hz hy
    have := hL S hs z hz
    have := le_hi hy
    have := (mem_filter.mp ht).2
    omega
  have h₂ : R.card ≤ (V.filter (fun z => ¬a<z)).card*2+s*g := by
    apply pivot (h.sub hr) (fun z => (card_le_card (filter_subset_filter _ hr)).trans (hg z))
    · intro S hs
      obtain ⟨z,hz,hz'⟩ := hp S (hr hs)
      exact ⟨z,mem_filter.mpr ⟨hz,by have := hR S hs z hz'; omega⟩,hz'⟩
    intro S hs T ht z hz hy
    have := hR S hs z hz
    have := lo_le hy
    have := hR' T ht
    omega
  have h₃ : (touch F X).card ≤ ((exterior n A).card+2*d)*g := by
    have hh := card_union_le (exterior n A) (Ioc (a-d) (a+d))
    rw [Int.card_Ioc] at hh
    exact (touch_card hg X).trans (Nat.mul_le_mul_right _ (by unfold X; omega))
  have h₄ : U.card+(touch F X).card=F.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have h₅ : L.card+R.card=U.card := card_filter_add_card_filter_not ..
  have h₆ : (V.filter (fun z => a<z)).card + (V.filter (fun z => ¬a<z)).card = V.card := card_filter_add_card_filter_not ..
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end ShortBound.Sleet

end
end Conjectures.Erdos272
