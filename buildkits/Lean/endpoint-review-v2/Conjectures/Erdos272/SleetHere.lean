module

public import Conjectures.Erdos272.SleetPay

/-! Repeated marks at one fixed core point cost only two layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open AtollReach (width labels_stripe firstWidth)
open Atoll (Valid zone)
variable {v : ℕ}

theorem two_fans (h : Batch n k s d Z G)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v) (x z : ℤ) :
    (fans (here G core x) z).card ≤ min v 2 := by
  apply le_min
  · apply le_trans _ (hv x z)
    apply card_le_card
    intro T ht
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h.entry (mem_filter.mp ht).1 (mem_filter.mp ht).2,hz⟩
  · apply le_trans _ (Hit.pair_fan h x z)
    apply card_le_card
    intro T ht
    obtain ⟨ht,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1,hz⟩,(mem_filter.mp ht).2⟩

theorem two_widths (hb : Pine.Band n A α β) (hs : 0 < s) (l : Data n k A G a)
    (h : Batch n k s d (zone n k s d A a) F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ M) (hr : Valid Δ α β u)
    (hq : 0 < M) (hi' : d*n ≤ M*d) (hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (here F core x) z).card ≤ v) (x y : ℤ) :
    (touch (here F core x) (zone n k s d A a ∩ stripe n d y)).card ≤
      min (running (width N u k s Δ M d α β) v)
        ((zone n k s d A a).card/d + 2 +
          running (fun j => width N u k s Δ M d α β (j+1)) (v-1)) := by
  let U := here F core x
  have hu' : U ⊆ F := filter_subset ..
  have he : column U d x = U := by
    refine Subset.antisymm (column_sub ..) ?_
    intro S hS
    exact mem_column.mpr ⟨hS,(mem_column.mp (h.entry (hu' hS) (mem_filter.mp hS).2)).2⟩
  have hw (w z : ℤ) : (fans (column U d w) z).card ≤ v :=
    (card_le_card (Cedar.fans_sub (column_sub ..) z)).trans (hv x z)
  have hh := h.sub hu'
  have hl := labels_stripe hb hs l hh (hu'.trans hf) hn hN hQ hr hq hi' hp hu rfl hw x y
  have ht := firstWidth hb hs l hh (hu'.trans hf) hn hN hQ hr hq hi' hp hu hw x y
  rw [he] at hl ht
  exact le_min hl ht

end ShortBound.Sleet

end
end Conjectures.Erdos272
