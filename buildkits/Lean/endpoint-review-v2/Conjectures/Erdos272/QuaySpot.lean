module

public import Conjectures.Erdos272.LedgeCost

/-! Rows meeting a fixed point in the core have fringe multiplicity at most two. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Quay
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Reach
open Atoll (Valid labels quota zone excess amount allowance)

theorem spots (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hc : ∀ S ∈ F, c ∈ core S) :
    F.card ≤ Z.card + (Holes.allowed n A (Spur.extent k s 1*d)).card := by
  have hv (z : ℤ) : (fans F z).card ≤ 2 := by
    apply le_trans _ (Hit.pair_fan h c z)
    apply card_le_card
    exact fun S hS => mem_filter.mpr ⟨hS,hc S (mem_filter.mp hS).1⟩
  have he : F ⊆ touch F Z := by
    intro S hS
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive hS)
    exact mem_filter.mpr ⟨hS,z,h.labels hS hz,hz⟩
  have hz := (card_le_card he).trans (fan_layers hv Z)
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at hz
  apply hz.trans
  apply Nat.add_le_add (card_filter_le ..)
  apply card_le_card
  intro z hz
  refine Spur.repeated (j:=1) (x:=c) hs l h hf ((mem_filter.mp hz).2.trans_le (card_le_card ?_))
  intro S hS
  obtain ⟨hS,hz⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨h.entry hS (hc S hS),hz⟩

theorem remaining {L : ℕ} (hL : 0 < L) (J : ℕ) :
    (∑ j ∈ range J, (Holes.allowed n A (L*(j+1))).card) ≤
      ∑ j ∈ range (n/L), (Holes.allowed n A (L*(j+1))).card := by
  let f := fun j => (Holes.allowed n A (L*(j+1))).card
  have he : (∑ j ∈ range J, f j) = ∑ j ∈ range (min J (n/L)), f j := by
    symm
    apply sum_subset (range_mono (min_le_left ..))
    intro j hj hj'
    simp only [mem_range] at hj hj'
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have ht := (mem_allowed.mp hz).2
    have hh : (away n A z).card ≤ n := by
      simpa only [card_board] using card_le_card (show away n A z ⊆ board n from filter_subset ..)
    have hr : j+1 ≤ n/L := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((mul_comm ..).le.trans (ht.trans hh))
    omega
  exact he.le.trans (sum_le_sum_of_subset (range_mono (min_le_right ..)))

end ShortBound.Quay

end
end Conjectures.Erdos272
