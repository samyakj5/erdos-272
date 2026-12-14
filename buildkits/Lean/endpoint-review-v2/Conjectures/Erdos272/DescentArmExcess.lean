module

public import Conjectures.Erdos272.DescentArmDiscount
public import Conjectures.Erdos272.DescentEvaluate

/-! Sum the excess over the selected threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint

variable {n M k t Q E i j : ℕ} {x : ℤ} {Y : Block}

/-- Total surcharge over the gaps i+1 through i+j. -/
def excess (M t Q i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => excess M t Q i k + (estimate M t (i+k+1) - Q)

theorem excess_eq (M t Q i j : ℕ) :
    excess M t Q i j = ∑ g ∈ Icc (i+1) (i+j), (estimate M t g - Q) := by
  induction j with
  | zero => simp [excess]
  | succ j ih => rw [← add_assoc i j 1,sum_Icc_succ_top (by omega),excess,ih]

theorem excess_add (M t Q i j k : ℕ) :
    excess M t Q i (j+k) = excess M t Q i j + excess M t Q (i+j) k := by
  induction k with
  | zero => simp [excess]
  | succ k ih => rw [← add_assoc j k 1,excess,excess,ih,add_assoc i j k,add_assoc (excess M t Q i j)]

theorem excess_side (hM : n ≤ M) (hx : x ∈ board n)
    (hy : Y ⊆ board n) (hn : x ∉ Y)
    (hs : (∀ y ∈ Y, x < y) ∨ (∀ y ∈ Y, y < x)) :
    ∑ y ∈ Y, (fee n t x y - Q) ≤ excess M t Q 0 M := by
  let f := fun y : ℤ => (y-x).natAbs
  have hf : Set.InjOn f Y := by
    intro y hy z hz he
    unfold f at he
    rcases hs with h|h <;> have := h y hy <;> have := h z hz <;> omega
  have hv : Y.image f ⊆ Icc 1 M := by
    intro g hg
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hg
    have hxy : y ≠ x := by rintro rfl; contradiction
    have := mem_board.mp hx
    have := mem_board.mp (hy hY)
    exact mem_Icc.mpr (by unfold f; omega)
  rw [excess_eq,zero_add,zero_add]
  apply le_trans _ (sum_le_sum_of_subset hv)
  rw [sum_image hf]
  apply sum_le_sum
  intro y hY
  have hxy : y ≠ x := by rintro rfl; contradiction
  exact Nat.sub_le_sub_right (estimate_bound (by omega : 0 < (y-x).natAbs) hM) _

theorem discount_of_excess (hM : n ≤ M) (he : 2*excess M t Q 0 M ≤ E) :
    Discount n t Q E := by
  intro x hx Y hy hn
  have hl : ∑ y ∈ Y, (fee n t x y - Q) ≤ E := by
    rw [← sum_filter_add_sum_filter_not Y (fun y => x < y)]
    have h₁ : Y.filter (fun y => x < y) ⊆ Y := filter_subset ..
    have h₂ : Y.filter (fun y => ¬x < y) ⊆ Y := filter_subset ..
    apply (Nat.add_le_add (excess_side hM hx (h₁.trans hy) (fun h => hn (h₁ h))
      (.inl fun _ h => (mem_filter.mp h).2)) (excess_side hM hx (h₂.trans hy)
      (fun h => hn (h₂ h)) (.inr (by
        intro y h
        have hm := (mem_filter.mp h).2
        have hxy : y ≠ x := by rintro rfl; exact hn (h₂ h)
        omega)))).trans
    rwa [← two_mul]
  have hg := sum_le_sum (s:=Y) (fun y _ =>
    show fee n t x y ≤ Q + (fee n t x y - Q) by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hg
  exact hg.trans (Nat.add_le_add_left hl _)

end PairRay.DescentArm
end
end Conjectures.Erdos272
