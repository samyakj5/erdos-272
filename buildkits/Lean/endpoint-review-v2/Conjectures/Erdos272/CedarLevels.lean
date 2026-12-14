module

public import Conjectures.Erdos272.CedarColumn

/-! A second common-label charge plus the tail in the core residue alone. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace ShortBound.Cedar
open CloseRows Holes Reach Slope
variable {n d k s v Q i Δ : ℕ} {Z V : Block} {F G A : Family} {x z a : ℤ}

theorem layers_col (h : Batch n k s d Z F)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v+2) (x : ℤ) :
    (column F d x).card ≤ Z.card + (multiplicity (column F d x) Z 1).card +
      (∑ j ∈ range v, (multiplicity (column F d x) (Z ∩ stripe n d x) (j+2)).card) +
      s*(v+2) := by
  obtain ⟨U,hU,hu,ht⟩ := discard h hv x
  let E := Z ∩ stripe n d x
  let H := column F d x
  have hz : (multiplicity H E 0).card + (multiplicity U (Z \ E) 0).card ≤ Z.card :=
    (combine hU inter_subset_left 0).trans (card_le_card (filter_subset ..))
  have hz' : (multiplicity H E 1).card + (multiplicity U (Z \ E) 1).card ≤
      (multiplicity H Z 1).card := combine hU inter_subset_left 1
  have hh := fan_layers (hv x) E
  have hw := fan_layers hu (Z \ E)
  rw [sum_range_succ',sum_range_succ',Nat.zero_add] at hh
  simp only [Nat.add_assoc,show 1+1=2 by rfl] at hh
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add] at hw
  change H.card ≤ (touch H E).card + (touch U (Z \ E)).card + s*(v+2) at ht
  unfold H E at *
  omega

theorem column_cap (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 150 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d) (hp : 0 < i)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x : ℤ) :
    (column F d x).card*unit ≤ Z.card*unit +
      (if 1 < v then labelAt k s Δ Q i 1 else 0)*n +
      (running (fun j => wAt k s Δ Q i (j+2)) (v-2)+s*v)*unit := by
  by_cases hv' : 2 ≤ v
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' hv'
    apply (Nat.mul_le_mul_right unit (layers_col h hv x)).trans
    rw [ite_eq_left (by omega),Nat.add_sub_cancel,running_eq,add_mul,add_mul,add_mul,add_mul,← add_assoc]
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add
    · apply Nat.add_le_add le_rfl
      exact (Nat.mul_le_mul_right _ (card_le_card (mult_sub hs l h hf x Z 1))).trans
        (exposure l.atlas hn hq hi hu _ _ _)
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro j _
    apply le_trans _ (w_rate l.atlas hi hp h.step_pos (exposure l.atlas hn hq hi hu k s (j+2)) x (by omega))
    apply card_le_card
    exact subset_inter (mult_sub hs l h hf _ _ _) ((filter_subset ..).trans inter_subset_right)
  have hh := tail_all hs l h hf hn hq hi hu hv x
  rw [show v-1=0 by omega,running_eq,sum_range_zero,zero_mul,add_zero] at hh
  exact hh.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

end ShortBound.Cedar

end
end Conjectures.Erdos272
