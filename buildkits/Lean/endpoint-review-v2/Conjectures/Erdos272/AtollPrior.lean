module

public import Conjectures.Erdos272.AtollArchSteps
public import Conjectures.Erdos272.CrestRoom
public import Conjectures.Erdos272.CrestArchSteps

/-! Retain the cost of labels used in earlier fringe layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Reach
open Pine (units)
open Hit (Base laterG witness_fan column_fan norm_later)
variable {Q P Y : ℕ}

def labels (n k d : ℕ) (A : Family) (a : ℤ) (s : ℕ) :=
  if s = 0 ∨ n/(k-s-1) < d then 0 else (Atoll.zone n k s d A a).card

open Crest (blank earlier rate)

theorem earlier_cap (l : Data n k A G a) (hs : 3*s+2 ≤ k) (hd : 0 < d)
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g) :
    running (fun j => (atStep G j d).card) s ≤
      Crest.rate k s * running (labels n k d A a) s + running earlier s * g := by
  rw [running_eq,running_eq,running_eq,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  by_cases he : j=0 ∨ n/(k-j-1) < d
  · have h₀ := blank l (by omega : 3*j+2 ≤ k) he
    rw [running] at h₀
    omega
  have hh := Atoll.make l (by omega : 3*j+2 ≤ k) hd
  have hsub : atStep G j d ⊆ atStep G s d := by
    intro S hS
    obtain ⟨hS,h₁⟩ := mem_filter.mp hS
    obtain ⟨h₂,h₃⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₂,h₃.trans hj.le⟩,h₁⟩
  have hf (z : ℤ) : (fans (atStep G j d) z).card ≤ g :=
    (card_le_card (filter_subset_filter _ hsub)).trans (hg z)
  have hV (S) (hS : S ∈ atStep G j d) : ∃ z ∈ Atoll.zone n k j d A a, z ∈ fringe S := by
    obtain ⟨z,hz⟩ := card_pos.mp (hh.positive hS)
    exact ⟨z,hh.labels hS hz,hz⟩
  have hu : units k j ≤ Crest.rate k s := by
    unfold Crest.rate units Pine.factor
    split_ifs <;> omega
  have hj₀ : j ≠ 0 := by omega
  rw [labels,ite_eq_right he,earlier,ite_eq_right hj₀]
  exact (Pine.counting hh hV hf).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _)

open Crest (floorPay)

theorem lower_labels (hb : Pine.Band n A lo hi) (hn : N ≤ n) (hk : 3*s+2 ≤ k) :
    floorPay N k s d lo * n ≤ running (labels n k d A a) s * unit := by
  unfold floorPay
  split
  case isFalse => simp
  next hc =>
    have ml (j : ℕ) (hj₀ : 1 ≤ j) (hj : j < s) : lo*n ≤ labels n k d A a j * unit := by
      have hr : (k-j-1)*d ≤ n := (Nat.mul_le_mul_right d (show k-j-1 ≤ k-2 by omega)).trans
        (hc.trans hn)
      have hd : d ≤ n/(k-j-1) := (Nat.le_div_iff_mul_le (by omega)).mpr ((mul_comm ..).trans_le hr)
      rw [labels,ite_eq_right (by omega)]
      refine hb.low.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      exact (include_exterior ((Nat.mul_le_mul_right d (show k-j-2 ≤ k-j-1 by omega)).trans hr)).trans fresh_sub
    have hh := sum_le_sum (s:=Ico 1 s) (fun j hj => ml j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
    rw [sum_const,smul_eq_mul,Nat.card_Ico,← sum_mul,← mul_assoc] at hh
    rw [running_eq]
    exact hh.trans (Nat.mul_le_mul_right _ (sum_le_sum_of_subset
      (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)))

end ShortBound.Atoll
end
end Conjectures.Erdos272
